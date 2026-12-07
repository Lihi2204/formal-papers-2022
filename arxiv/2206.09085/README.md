# Formalization of *Ambiguity Tube MPC* (`arXiv:2206.09085`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`Papers.arxiv_2206_09085`) of *Ambiguity Tube MPC* by Fan Wu, Mario E. Villanueva, and Boris Houska (`arXiv:2206.09085`, 2022-06-17), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Source & Attribution

- **Title**: *Ambiguity Tube MPC*
- **Author(s)**: Fan Wu, Mario E. Villanueva, Boris Houska
- **Copyright**: Copyright © 2022 Fan Wu, Mario E. Villanueva, Boris Houska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09085 (`arXiv:2206.09085v1`); arXiv math.OC
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Discrepancy Summary

All definitions, theorems, counterexamples, and repaired results in `Papers.arxiv_2206_09085` compile with zero `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms or external axiomatized pillars.

Several statements in the preprint (`arXiv:2206.09085`) do not hold verbatim under the exact hypotheses written in the paper. Rather than weakening or omitting those parts of the paper, this formalization proves explicit counterexamples under all stated assumptions together with sharp repaired theorems covering the valid stochastic MPC and linear-implementation scope:

- **Hilbert–Sobolev metric $d_{\mathcal{L}}$**: Only a pseudometric on null-volume domains (`not_metricSpace_hilbertSobolevDist_singleton`); repaired to a full metric when $\overline{\mathrm{int}(X)} = X$ (`hilbertSobolevMetricSpace`).
- **Lemma 1 & Corollary 1 ($\Phi$ and $F$ Lipschitz continuity)**: Compactness under $d_{\mathcal{L}}$ alone implies neither a uniform Lipschitz bound (`not_uniform_lipschitzWith_tentPolicy`) nor continuity of $\Phi$ in dimension $n_x \ge 2$ (`exists_compact_transitionPhi_not_continuous_hilbertSobolev`), and the proof's constant $\gamma_2 |X| |W| d_{\mathcal{L}}$ fails in 1D (`counterexample_transitionPhi_paperBound`); repaired on any `AncillaryFamily` (`lipschitzWith_transitionPhi`, `lipschitzWith_ambiguityTransition`), instantiated for 1D Sobolev families on $[a,b]$ ($a<b$) and finite-dimensional affine families.
- **Lemma 2, Corollary 2, Theorem 2 (supermartingale), Theorem 3 (robust stability)**: Affinity of $F$, concavity of $J$, the closed-loop supermartingale property of $\mathcal{V}$, and robust stability all fail in general for non-singleton disturbance ambiguity sets $\Omega \in \mathcal{K}(W)$ (`counterexample_non_singleton_concaveCost`, `not_supermartingale_mpcValue_nonSingleton`, `not_isRobustlyStable_nonSingleton`); all four are proved in full for singleton disturbance sets $\Omega = \{\omega\}$ (`isProperAmbiguityMeasure_auxCost_singleton`, `costToGo_weightedMinkowski_ge_singleton`, `supermartingale_mpcValue_singleton`, `isRobustlyStable_singleton`).
- **Theorem 4 (robust asymptotic stability)**: Exact target-set hitting $p_k(Y^\star) \to 1$ fails even for singleton $\Omega = \{\delta_0\}$ (`not_isRobustlyAsymptoticallyStable_singleton`); repaired for singleton $\Omega = \{\omega\}$ via neighborhood convergence $p_k(\mathcal{N}_\varepsilon(Y^\star)) \to 1$ and Borel–Cantelli almost-sure convergence $\mathrm{dist}_2(y_k, Y^\star) \to 0$ (`IsNeighborhoodAsympStable`, `isNeighborhoodAsympStable_singleton`).
- **Section 4.2 (Stein Lyapunov factor & Lemma 3)**: An arbitrary spectral-radius bound $\overline{\lambda} \ge \rho(A+BK)$ fails to contract the $\Sigma$-weighted norm on non-normal Schur-stable matrices (`not_weightedNorm_contraction_paperBound_nilpotentShift2`, `not_lyapunovDescent_paperBound_nilpotentShift2`), and pointwise ancillary descent (Eq. (44)) does not imply Assumption 3 on multi-measure sets $P \in \mathcal{K}(X)$ (`not_lemma3_general_ambiguitySet`); repaired via the sharp contraction factor `steinContractionFactor` and $\alpha$-split descent (`lemma3_proper_and_admissible`, `steinTerminalCost_isAdmissible`).
- **Section 4.4 (numerical illustration)**: Formalized end-to-end on the paper's 2D nonlinear system with normalized uniform disturbance `illusUniformWbar` ($1/2$ density factor on $\{0\} \times [-1,1]$) and simulated closed-loop plots (`figureA.eps.png`, `figureB.eps.png` illustrating constraint violation trade-off for $\tau = 1/10$ vs $\tau = 10$ and convergence into $Y^\star$).

Full citation-level details for every discrepancy and repair appear in [Formalization Notes](#formalization-notes).

## Module Map

Entry point: [`Papers/arxiv-2206.09085.lean`](Papers/arxiv_2206_09085/)

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| `WassersteinHyperspace.lean` | $\mathcal{P}(X)$, $\mathcal{K}(X)$, $d_{\mathrm{W}}$, $d_{\mathrm{H}}$, Minkowski sum, support function, enclosure $\preceq$ & Prop. 1 | Notation, Sec. 2.3 |
| `HilbertSobolevMetric.lean` | `LipPolicy`, weak Jacobian via Rademacher, $d_{\mathcal{L}}$, $\overline{\mathrm{int}(X)}=X$ metric & $\{0\}$ counterexample | Notation |
| `PolicyCounterexamples.lean` | 1D tent sequence & 2D radial log-spike $d_{\mathcal{L}}$-compact counterexamples | Sec. 2.2 |
| `HilbertSobolevPolicy.lean` | Affine laws, 1D Sobolev $H^1 \hookrightarrow C^0$ embedding, `AncillaryFamily` & concrete instances | Sec. 2.1–2.2 |
| `ControlSystem.lean` | Projection, Markovian kernel $\mathcal{N}$, transition $\Phi$, repaired Lemma 1, bound & 2D counterexamples, TV remark | Sec. 2.1–2.2 |
| `AmbiguityTube.lean` | Transition map $F$, repaired Corollary 1, ambiguity tubes, proper measures, Examples 3–4 | Sec. 2.3–2.4 |
| `MPCDefs.lean` | Density/RN remark, `forwardAmbiguityTube`, MPC problem, Weierstrass existence & Polish structure | Intro Remark, Sec. 2.5 |
| `MPCFeedback.lean` | Measurable feedback $\mu_{\mathrm{MPC}}$ (Kuratowski–Ryll-Nardzewski), Assumptions 2–3, CLF corollary | Sec. 2.5, 3.1 |
| `MPCValueContinuity.lean` | Unconditional Berge continuity of $\mathcal{V}$ (Theorem 1) via Hahn–Banach & coupling thickening | Sec. 2.5 |
| `ConcaveCost.lean` | $\mathcal{J}_\mu$, $J(Q)$, non-singleton counterexample, singleton Lemma 2, Corollary 2, Jensen inequality | Sec. 3.2 |
| `Supermartingale.lean` | Infinite product paths, filtrations, non-singleton counterexample, singleton Theorem 2 | Sec. 3.3 |
| `StabilityDefs.lean` | Target set $Y^\star$, stability predicates, Bucy's maximal inequality, singleton Theorem 3 | Sec. 3.4 |
| `StabilityCounterexample.lean` | Non-singleton failure of Theorem 3 & singleton failure of exact-hit Theorem 4 | Sec. 3.4 |
| `LinearLyapunov.lean` | Schur stability, Stein matrix, sharp contraction factor, Jordan counterexample, minimal RPI | Sec. 4.2 |
| `LinearMPCSetup.lean` | Projected linear system, parametric affine laws, shifted disturbances, Remark 8 | Sec. 4.1 |
| `LinearMPCCosts.lean` | Linear stage/terminal costs, Example 6, Lemma 3 counterexample & $\alpha$-split repair, hybrid feedback | Sec. 4.2 |
| `LinearMPCImplementation.lean` | Pre-computed $Z_k, q_k, S_k, S_N$, convexity, exact online convex MPC equivalence | Sec. 4.3 |
| `NumericalIllustration.lean` | 2D nonlinear system matrices, minimal RPI box, invariant ball, $\Theta_\tau$ & $\Pi_\tau$ descent | Sec. 4.4 |
| `Stability.lean` | Repaired Theorem 4 (`IsNeighborhoodAsympStable`), hybrid stability, end-to-end 2D bridge | Sec. 3.4, 4.2, 4.4 |

### Shared Upstream Carriers Reused

- `Mathlib`: `EuclideanSpace ℝ (Fin n)`, `WithLp`, `ProbabilityMeasure`, `Measure.infinitePi`, `Supermartingale`, `ConvexOn`, Rademacher differentiability, Arzelà–Ascoli, Hahn–Banach separation, Borel–Cantelli, optional stopping.
- `TauCeti`: `TauCeti.WassersteinSpace` (Kantorovich–Rubinstein, compactness, completeness, finite-support approximation, mixtures, separability, weak convergence) and `TauCeti.Analysis.Convex.Caratheodory`.
- `PaperLib`: `PaperLib.MeasureTheory.Constructions.BergeMaximum` (`continuous_correspondenceSup`) and `PaperLib.Probability.Coupling.PseudoMinorization`.

## Verification

```bash
lake build
lake exe axioms --module 'Papers.arxiv_2206_09085'
```

## Formalization Notes

This document records discrepancies between literal statements in Fan Wu, Mario E. Villanueva, and Boris Houska, *"Ambiguity Tube MPC"* (`arXiv:2206.09085`, 2022-06-17, `paper.tex`), and the mathematically valid versions established in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Hilbert–Sobolev distance $d_{\mathcal{L}}$ is a pseudometric on null-volume domains
- **Source location**: `paper.tex:84–90` (`arXiv:2206.09085`, Introduction Notation).
- **Discrepancy**: The preprint states that $(\mathcal{L}(R_1, R_2), d_{\mathcal{L}})$ is a metric space for arbitrary compact $R_1 \in \mathbb{K}(\mathbb{R}^n)$ and $R_2 \in \mathbb{K}(\mathbb{R}^m)$. However, $d_{\mathcal{L}}(\mu, \nu)$ integrates over Lebesgue measure on $R_1$; when $R_1$ has Lebesgue measure zero (for example $R_1 = \{0\} \subseteq \mathbb{R}$), distinct Lipschitz maps satisfy $d_{\mathcal{L}}(\mu_0, \mu_1) = 0$.
- **Counterexample**: `Papers.arxiv_2206_09085.exists_ne_hilbertSobolevDist_eq_zero_singleton` and `Papers.arxiv_2206_09085.not_metricSpace_hilbertSobolevDist_singleton` (`HilbertSobolevMetric.lean`) construct $X = \{0\} \subseteq \mathbb{R}$, $U = [0, 1]$, and constant policies $\mu_0 \equiv 0 \ne \mu_1 \equiv 1$ with $d_{\mathcal{L}}(\mu_0, \mu_1) = 0$.
- **Repair**: Assuming $\overline{\mathrm{int}(X)} = X$ (satisfied by all non-degenerate boxes and closed balls), definiteness holds and $d_{\mathcal{L}}$ is a genuine metric (`Papers.arxiv_2206_09085.hilbertSobolevDist_eq_zero_iff_of_closure_interior_eq`, `Papers.arxiv_2206_09085.hilbertSobolevMetricSpace`).

### 2. Lemma 1, its policy-perturbation bound, and Corollary 1 require uniform Lipschitz and $C^0$-domination hypotheses
- **Source location**: `paper.tex:206–257` (Lemma 1), `paper.tex:291–302` (Corollary 1), `arXiv:2206.09085`.
- **Discrepancies**:
  1. The proof of Lemma 1 asserts (`paper.tex:229–230`) that $d_{\mathcal{L}}$-compactness of $\mathcal{U} \in \mathbb{K}(\mathcal{L}(X, U))$ implies all functions in $\mathcal{U}$ are uniformly Lipschitz continuous. On $X = [0, 1], U = [0, 1]$, a sequence of tent policies of shrinking width and growing slope converges to $0$ in $d_{\mathcal{L}}$ (forming a $d_{\mathcal{L}}$-compact set) while its Lipschitz constants diverge.
  2. In dimension $n_x \ge 2$ (e.g., $X = [0, 1]^2$), $H^1(X)$ does not embed into $C^0(X)$, so $d_{\mathcal{L}}$-compactness of $\mathcal{U}$ does not make $\mu \mapsto \Phi(p, \mu, \omega)$ continuous or Lipschitz.
  3. The proof bound (`paper.tex:249–256`) uses the constant $\gamma_2 |X| |W| d_{\mathcal{L}}(\mu, \nu)$ without Lebesgue volume/trace scaling; for $X = [0, 1/2], W = [0, 1/2], U = [0, 1]$ and $f(x, u, w) = u$, the true Wasserstein distance exceeds $\gamma_2 |X| |W| d_{\mathcal{L}}(\mu, \nu)$.
- **Counterexamples**:
  - `Papers.arxiv_2206_09085.not_uniform_lipschitzWith_tentPolicy` (`PolicyCounterexamples.lean`) with `isCompact_tentPolicySet`.
  - `Papers.arxiv_2206_09085.exists_compact_transitionPhi_not_continuous_hilbertSobolev` (`ControlSystem.lean`) built from `Papers.arxiv_2206_09085.tendsto_logSpikePolicy_center_ne_zero` (`PolicyCounterexamples.lean`) on $X = [0, 1]^2$.
  - `Papers.arxiv_2206_09085.counterexample_transitionPhi_paperBound` (`ControlSystem.lean`), giving $1/2 > \frac{1}{4}\sqrt{1/2}$.
- **Repair**: Formalized via `Papers.arxiv_2206_09085.AncillaryFamily` (`HilbertSobolevPolicy.lean`), pairing a $d_{\mathcal{L}}$-compact policy family with a finite uniform Lipschitz constant and uniform $C^0$-domination by $d_{\mathcal{L}}$. This restores joint Lipschitz continuity of $\Phi$ (`Papers.arxiv_2206_09085.lipschitzWith_transitionPhi`) and $F$ (`Papers.arxiv_2206_09085.lipschitzWith_ambiguityTransition`), and is instantiated unconditionally for arbitrary bounded-Lipschitz families on non-degenerate 1D intervals (`sobolev1DFamily`, `lipschitzWith_transitionPhi_sobolev1D`) and for finite-dimensional affine policy families (`affineSobolevFamily`, `lipschitzWith_transitionPhi_affine`, `parametricAffineFamily`).

### 3. Lemma 2, Corollary 2, and auxiliary problem (20) for non-singleton $\Omega$
- **Source location**: `paper.tex:517–630` (Eq. (20), Lemma 2, Corollary 2, `arXiv:2206.09085`).
- **Discrepancies**:
  1. Lemma 2 claims (`paper.tex:547–548`) that $F(\theta P \oplus (1 - \theta) Q, \nu) = \theta F(P, \nu) \oplus (1 - \theta) F(Q, \nu)$ for arbitrary $\Omega \in \mathcal{K}(W)$, and Corollary 2 deduces weighted-Minkowski concavity of $J$. While the left-to-right inclusion holds for all $\Omega$ (`ambiguityTransition_weightedMinkowski_subset`), the equality and concavity fail whenever $\Omega$ has at least two elements: $\theta F(P,\nu) \oplus (1-\theta)F(Q,\nu)$ pairs two independent disturbance laws $\omega_1, \omega_2 \in \Omega$, whereas $F(\theta P \oplus (1-\theta)Q, \nu)$ uses a single $\omega \in \Omega$.
  2. Minor notation note: line `paper.tex:525` writes $P_N = P^\star$ with unquantified $P^\star$ in Eq. (20), whereas lines `paper.tex:566` and `paper.tex:618–628` (in the proof of Corollary 2) omit $P_N = P^\star$; the formalization uses the intended form without $P_N = P^\star$.
- **Counterexample**: `Papers.arxiv_2206_09085.counterexample_non_singleton_concaveCost` (`ConcaveCost.lean`) exhibits a 1D Lipschitz system on $X = [-1, 1]$ with $\Omega = \{\delta_{-1/2}, \delta_{1/2}\}$, $N = 1$, $L = 0$, and $M(P) = \max_{p \in P}\int x^2\,\mathrm{d}p$ giving $J(\{\delta_{-1/2}\}) = J(\{\delta_{1/2}\}) = 1$, $J(\frac{1}{2}\{\delta_{-1/2}\} \oplus \frac{1}{2}\{\delta_{1/2}\}) = \frac{1}{2} < 1$, and strict inequality between $F(\frac{1}{2}Q \oplus \frac{1}{2}Q', \mu_0)$ and $\frac{1}{2}F(Q, \mu_0) \oplus \frac{1}{2}F(Q', \mu_0)$.
- **Repair**: For every singleton disturbance ambiguity set $\Omega = \{\omega\}$ (stochastic MPC), $F$ (`ambiguityTransition_weightedMinkowski_singleton`), $\mathfrak{P}_k$, and $\mathcal{J}_\mu$ are exact Minkowski-affine (`Papers.arxiv_2206_09085.isProperAmbiguityMeasure_auxCost_singleton`), and $J$ is weighted-Minkowski concave (`Papers.arxiv_2206_09085.costToGo_weightedMinkowski_ge_singleton`), yielding the continuous Jensen inequality `Papers.arxiv_2206_09085.integral_mpcValue_le_costToGo_singleton`.

### 4. Theorems 2 and 3 fail for general non-singleton $\Omega$ and hold for singleton $\Omega = \{\omega\}$
- **Source location**: `paper.tex:667–708` (Theorem 2), `paper.tex:742–749` (Theorem 3, `arXiv:2206.09085`).
- **Discrepancy**: Theorem 2 relies on Corollary 2 (Eq. (37)), and Theorem 3 relies on Theorem 2. When $\Omega$ is non-singleton, $\mathcal{V}(y_k)$ need not be a supermartingale along the closed-loop system under Assumptions 1–3, and the closed-loop system need not be robustly stable with respect to $Y^\star = \mathrm{argmin}_{y \in X} \mathcal{V}(y)$.
- **Counterexamples**:
  - `Papers.arxiv_2206_09085.not_supermartingale_mpcValue_nonSingleton` (`Supermartingale.lean`): on $X = [0, 6]$ with non-singleton $\Omega$, $N = 2$, $L = 0$, and proper admissible $M$, $\mathcal{V}(3) = 5/2 < 3 = \mathbb{E}[\mathcal{V}(y_1) \mid y_0 = 3]$.
  - `Papers.arxiv_2206_09085.not_isRobustlyStable_nonSingleton` (`StabilityCounterexample.lean`): on $X = [0, 1]$ with Lipschitz dynamics, non-singleton $\Omega$, proper admissible $(L, M)$, and $Y^\star = \{0\}$, states $y_0 \to 0$ leave $\mathcal{N}_{1/2}(Y^\star)$ at a finite horizon time with probability $1$.
- **Repair**: For singleton $\Omega = \{\omega\}$, $\mathcal{V}(y_k)$ is a genuine supermartingale (`Papers.arxiv_2206_09085.supermartingale_mpcValue_singleton`, `Papers.arxiv_2206_09085.supermartingale_mpcValue_singleton_coord`), and robust stability holds (`Papers.arxiv_2206_09085.isRobustlyStable_singleton`) via Bucy's maximal inequality (`Papers.arxiv_2206_09085.prob_exists_le_supermartingale`) applied to $\mathcal{V} - \mathcal{V}^\star$ without requiring $\mathcal{V}^\star = 0$ (`paper.tex:717`).

### 5. Theorem 4 fails in its exact target-set sense $p_k(Y^\star) \to 1$ even for singleton $\Omega$
- **Source location**: `paper.tex:732–737, 766–786` (Theorem 4, `arXiv:2206.09085`).
- **Discrepancy**: The preprint defines robust asymptotic stability as requiring $\lim_{k \to \infty} p_k(Y^\star) = 1$. Even for a deterministic singleton contraction $x_{k+1} = x_k / 2$ on $X = [0, 1]$ satisfying Assumptions 1–3 and positive definiteness of $L$ with respect to $Y^\star = \{0\}$, the trajectory from $y_0 = 1$ has $p_k = \delta_{2^{-k}}$, so $p_k(Y^\star) = 0$ for all $k$.
- **Counterexample**: `Papers.arxiv_2206_09085.not_isRobustlyAsymptoticallyStable_singleton` (`StabilityCounterexample.lean`).
- **Repair**: Replacing $p_k(Y^\star) \to 1$ with neighborhood probability convergence $\lim_{k \to \infty} p_k(\mathcal{N}_\varepsilon(Y^\star)) = 1$ for all $\varepsilon > 0$ and Borel–Cantelli almost-sure distance convergence $\mathrm{dist}_2(y_k, Y^\star) \to 0$ (`Papers.arxiv_2206_09085.IsNeighborhoodAsympStable`), the theorem holds unconditionally for every singleton disturbance set $\Omega = \{\omega\}$ (`Papers.arxiv_2206_09085.isNeighborhoodAsympStable_singleton`, `Papers.arxiv_2206_09085.tendsto_prob_targetNeighborhood_singleton`, `Papers.arxiv_2206_09085.ae_tendsto_infDist_target_singleton`).

### 6. Section 4.2 spectral-radius contraction bound and Lemma 3 on multi-measure sets
- **Source location**: `paper.tex:866–924` (Section 4.2, Eq. (44), Lemma 3, `arXiv:2206.09085`).
- **Discrepancies**:
  1. For the Stein solution $(A + BK)^\top \Sigma (A + BK) + I = \Sigma$, choosing an arbitrary upper bound $|\lambda_{\max}(A + BK)| \le \overline{\lambda} < 1$ on the spectral radius does not guarantee $\|(A + BK) x\|_\Sigma \le \overline{\lambda}\,\|x\|_\Sigma$ or ancillary descent (Eq. (44)) when $A + BK$ is non-normal.
  2. Pointwise ancillary descent (Eq. (44): $\Theta(x, 0) + \max_{w \in W} \Pi(f(x, Kx, w)) \le \Pi(x)$) implies $L(P, \mu_0) + M(F(P, \mu_0)) \le M(P)$ for every singleton $P = \{p\}$, but does not imply it for general multi-measure sets $P \in \mathcal{K}(X)$ because $\max_{p \in P}\int \Theta(\cdot, 0)\,\mathrm{d}p$ and $\max_{p \in P}\int \Pi(f(\cdot, K\cdot, w))\,\mathrm{d}p$ can be attained at distinct measures in $P$ (cf. also the typographic `$M(x)$` for `$M(P)$` at `paper.tex:917`).
- **Counterexamples**:
  - `Papers.arxiv_2206_09085.not_weightedNorm_contraction_paperBound_nilpotentShift2` and `Papers.arxiv_2206_09085.not_lyapunovDescent_paperBound_nilpotentShift2` (`LinearLyapunov.lean`) on the Schur-stable Jordan block `nilpotentShift2` ($\rho = 0$, $\overline{\lambda} = 1/10$).
  - `Papers.arxiv_2206_09085.not_lemma3_general_ambiguitySet` (`LinearMPCCosts.lean`) on $X = [0, 1]^2$ and $P = \{\delta_{e_1}, \delta_{e_2}\}$, giving $L(P, \mu_0) + M(F(P, \mu_0)) = 8/5 > 1 = M(P)$ while Eq. (44) holds everywhere on $X$.
- **Repairs**:
  - Using the sharp Stein contraction factor $\alpha = \sqrt{1 - \|\Sigma\|_{\mathrm{op}}^{-1}} < 1$ (`Papers.arxiv_2206_09085.steinContractionFactor`) restores exact norm contraction (`weightedNorm_mulVec_steinMatrix_le`) and terminal descent (`steinTerminalCost_max_descent`).
  - Pointwise Eq. (44) holds for all singletons (`Papers.arxiv_2206_09085.lemma3_singleton_descent`), while splitting the descent into $\Theta(x, 0) \le (1 - \alpha)\Pi(x)$ and $\max_{w \in W} \Pi(f(x, Kx, w)) \le \alpha\,\Pi(x)$ proves Assumptions 2 and 3 for all $P \in \mathcal{K}(X)$ (`Papers.arxiv_2206_09085.lemma3_proper_and_admissible`, `Papers.arxiv_2206_09085.steinTerminalCost_isAdmissible`).

### 7. Section 4.3–4.4 forward-invariance assumption and disturbance density normalization
- **Source location**: `paper.tex:971–972` (`S_k`, `S_N`), `paper.tex:1037–1048` (`arXiv:2206.09085`).
- **Notes**:
  1. Equivalence between the pre-computed unprojected convex MPC problem (Section 4.3) and the ambiguity tube MPC problem (Section 2.5) requires the reachable tubes `z_k ⊕ Z_k ⊕ Z̄_k` to stay inside the forward-invariant state domain $X$, stated explicitly in `Papers.arxiv_2206_09085.onlineLinearMPCValue_eq_mpcValue` (`LinearMPCImplementation.lean`).
  2. At `paper.tex:1042–1048`, the density $\rho(w) = \mathfrak{d}(w_1)$ on $w_2 \in [-1, 1]$ omits the normalization factor $1/2$ needed so that $\omega(W) = 1$; the formalization uses the normalized probability measure $\frac{1}{2}\mathfrak{d}(w_1)\mathbf{1}_{[-1,1]}(w_2)$ (`Papers.arxiv_2206_09085.illusUniformWbar`, `Stability.lean`).
