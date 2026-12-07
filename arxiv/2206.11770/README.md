# Asymptotic Flocking for the Cucker–Smale Model with Time-Variable Time Delays

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the multi-agent delayed Cucker–Smale flocking analysis from Elisa Continelli, *Asymptotic flocking for the Cucker-Smale model with time variable time delays*.

## Formalization Notes

Notes on the necessity of the lower-envelope divergence hypothesis and minor typographical slips in intermediate derivations encountered while formalizing Elisa Continelli, *Asymptotic flocking for the Cucker-Smale model with time variable time delays* (`arXiv:2206.11770v2`, DOI: `10.1007/s10440-023-00625-y`, compiled source `main.tex`).

### 1. Necessity of the Lower-Envelope Divergence Hypothesis in Theorem 1.1 (Lines 106–118 and 493–498)

#### Note

In `main.tex` (`arXiv:2206.11770v2`, Theorem 1.1, Eq. (1.5), lines 106–118), the influence function $\psi : \mathbb{R} \to \mathbb{R}$ is assumed to be positive, bounded, continuous, and to satisfy the lower-envelope divergence condition
$$\int_0^\infty \min_{r \in [0, x]} \psi(r)\,dx = \infty,$$
without assuming that $\psi$ is nonincreasing. In Section 3 (Eq. (3.9), lines 493–498), the proof deduces an a priori bound on $\sup_{s \in [-\bar{\tau}, \infty)} d_X(s)$ from the inequality
$$\frac{e^{-K\bar{\tau}}}{3} \int_0^{R_\infty} \min\left\{e^{-K\bar{\tau}} \min_{\sigma \in [0, r]} \psi(\sigma), \frac{e^{-2K\bar{\tau}}}{\bar{\tau}}\right\} dr \le \mathcal{L}(2\bar{\tau}).$$
When $\psi$ is nonincreasing (Remark 1.2, Eq. (1.8), as in Rodríguez Cartabia, *Discrete Contin. Dyn. Syst.* 42 (2022), 2409–2432), $\min_{\sigma \in [0, r]} \psi(\sigma) = \psi(r)$, so Eq. (1.5) reduces to $\int_0^\infty \psi(x)\,dx = \infty$. When $\psi$ is not assumed nonincreasing, however, $\underline{\psi}(r) := \min_{\sigma \in [0, r]} \psi(\sigma)$ can decay strictly faster than $\psi(r)$ (for instance, if $\psi$ consists of narrow tall spikes on a rapidly decaying baseline), so $\int_0^\infty \psi(r)\,dr = \infty$ does not imply $\int_0^\infty \underline{\psi}(r)\,dr = \infty$, and unconditional flocking can fail if the running minimum is omitted.

#### Necessity Counterexample in Lean

In [`Counterexample.lean`](Papers/arxiv_2206_11770/Counterexample.lean) (`exists_delayedCuckerSmale_counterexample_unrepaired`), we prove the necessity of the running-minimum hypothesis in Theorem 1.1 by constructing an explicit two-particle ($N = 2$, $d = 1$) classical global solution on $[-1/2, \infty)$ with constant delay bound $\bar{\tau} = 1/2$, continuous variable delay $\tau(t) \in [0, 1/2]$, and continuous positive bounded influence function $\psi : \mathbb{R} \to (0, 1/12]$ satisfying $\lim_{R \to \infty} \int_0^R \psi(r)\,dr = \infty$ (and $\int_{(0, \infty)} \psi(r)\,dr = \infty$), such that:

1. $x_0(t) = -x_1(t) \ge 1 + \frac{3}{4} t$ for all $t \ge 0$, so $d_X(t) = 2 x_0(t) \ge 2 + \frac{3}{2} t \to \infty$ (no uniform spatial diameter bound $d^*$ exists);
2. $v_0(t) = -v_1(t) \in [3/4, 1]$ for all $t \ge -1/2$, so $d_V(t) \ge 3/2$ for all $t \ge -1/2$ (no exponential decay or convergence $\lim_{t \to \infty} d_V(t) = 0$ holds).

#### Formalization of Theorem 1.1 and Remark 1.2

In [`Flocking.lean`](Papers/arxiv_2206_11770/Flocking.lean):

- `Papers.arxiv_2206_11770.unconditionalFlocking` formalizes Theorem 1.1 under the lower-envelope divergence hypothesis of `arXiv:2206.11770v2`:
  $$\lim_{R \to \infty} \int_0^R \left(\min_{\sigma \in [0, r]} \psi(\sigma)\right) dr = \infty.$$
- `Papers.arxiv_2206_11770.unconditionalFlocking_of_antitone` formalizes Remark 1.2, showing that when $\psi$ is additionally nonincreasing on $[0, \infty)$, $\lim_{R \to \infty} \int_0^R \psi(r)\,dr = \infty$ suffices and yields the same unconditional flocking and exponential velocity-decay conclusions.

### 2. Minor Typographical Slips in Intermediate Derivations

The following minor typographical slips appear in intermediate formulas of `main.tex` and are corrected automatically in the formal proofs:

1. **Line 390 (Proof of Lemma 2.7)**: The second sum in $S_1 + S_2$ is written with index $l \ne i$ instead of $l \ne j$ (corrected to $l \ne j$ on line 401).
2. **Line 425 (Proof of Lemma 2.7)**: The integrand factor is printed as $(K - e^{K\bar{\tau}})\phi(s - \bar{\tau})$ rather than $(K - e^{K\bar{\tau}}\phi(s - \bar{\tau}))$ (corrected on line 426).
3. **Line 440 (Proof of Lemma 2.7)**: The upper integration limit writes $n\tau_1 - \bar{\tau}$ for $n\bar{\tau} - \bar{\tau}$, and the citation to Eq. (2.16) refers to Eq. (2.17) (line 366).
4. **Lines 490, 493, 496, and 502 (Section 3)**: The upper integration limit / interval endpoint is written as $\bar{\tau} R_V^0 + 2 M_X^0 + \cdots$ rather than $2\bar{\tau} R_V^0 + 4 M_X^0 + \cdots$ from Lemma 2.4 (Eq. (2.8), line 228) and the definition of $\mathcal{L}(t)$ (line 478). The formalization consistently uses $2\bar{\tau} R_V^0 + 4 M_X^0 + \cdots$.

## Source & Attribution

- **Title**: *Asymptotic flocking for the Cucker-Smale model with time variable time delays*
- **Author(s)**: Elisa Continelli
- **Copyright**: Copyright © 2022 Elisa Continelli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11770v2 (`arXiv:2206.11770v2`); DOI: https://doi.org/10.1007/s10440-023-00625-y
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Standard Lean axioms**: Every theorem and counterexample in `Papers/arxiv_2206_11770/` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms.
- **Solution existence**: In Section 1 of the preprint, existence and uniqueness of global solutions to the delay differential system are cited to classical functional differential equation theory (Halanay; Hale–Lunel) rather than proved in the paper. Accordingly, all main results are stated for every classical global solution `IsDelayedCuckerSmaleSol` on $[-\bar{\tau}, \infty)$.
- **Lower-envelope divergence (`## Formalization Notes`)**: Theorem 1.1 of `arXiv:2206.11770v2` proves unconditional flocking for a positive, bounded, continuous influence function $\psi : \mathbb{R} \to \mathbb{R}$ assuming lower-envelope divergence $\int_0^\infty (\min_{\sigma \in [0, r]} \psi(\sigma))\,dr = \infty$, without assuming $\psi$ is nonincreasing. As shown in `Counterexample.lean` and `## Formalization Notes`, the running minimum is necessary: $\int_0^\infty \psi(x)\,dx = \infty$ alone is insufficient without monotonicity. Both Theorem 1.1 (`unconditionalFlocking`) and the nonincreasing corollary Remark 1.2 under $\int_0^\infty \psi(r)\,dr = \infty$ (`unconditionalFlocking_of_antitone`) are proved in `Flocking.lean`.

## Mathematical Overview

Consider $N \ge 2$ agents in $\mathbb{R}^d$ (`EuclideanSpace ℝ (Fin d)`) governed for $t > 0$ by
$$\frac{d}{dt} x_i(t) = v_i(t), \qquad \frac{d}{dt} v_i(t) = \sum_{j \ne i} a_{ij}(t)\bigl(v_j(t - \tau(t)) - v_i(t)\bigr),$$
with normalized delayed communication weights
$$a_{ij}(t) = \frac{1}{N - 1} \psi\bigl(\|x_i(t) - x_j(t - \tau(t))\|\bigr)$$
and continuous time-varying delay $\tau : [0, \infty) \to [0, \bar{\tau}]$ ($\bar{\tau} > 0$). Let
$$d_X(t) = \max_{i, j} \|x_i(t) - x_j(t)\|, \qquad d_V(t) = \max_{i, j} \|v_i(t) - v_j(t)\|, \qquad D_n = \max_{i, j} \max_{s, t \in [(n-1)\bar{\tau}, n\bar{\tau}]} \|v_i(s) - v_j(t)\|.$$

1. **Directional window invariance & uniform bounds (`Preliminaries.lean`)**: For every $w \in \mathbb{R}^d$ and $T \ge 0$, $\langle v_i(t), w \rangle$ stays within its $[T - \bar{\tau}, T]$ extremum bounds for all $t \ge T - \bar{\tau}$. Consequently, $D_{n+1} \le D_n$, $\|v_i(t)\| \le R_V^0$, and $\|x_i(t) - x_j(t - \tau(t))\| \le 2\bar{\tau} R_V^0 + 4 M_X^0 + d_X(t - \bar{\tau})$.
2. **Three-step velocity contraction (`Preliminaries.lean`)**: Setting $K = \|\psi\|_\infty$, $\psi_t = \min_{r \in [0, 2\bar{\tau}R_V^0 + 4M_X^0 + \max_{s \in [-\bar{\tau}, t]} d_X(s)]} \psi(r)$, and $\phi(t) = \min\{e^{-K\bar{\tau}}\psi_t, e^{-2K\bar{\tau}}/\bar{\tau}\}$, every $n \ge 2$ satisfies
   $$D_{n+1} \le \left(1 - e^{-K\bar{\tau}} \int_{(n-2)\bar{\tau}}^{(n-1)\bar{\tau}} \phi(s)\,ds\right) D_{n-2}.$$
3. **Lyapunov functional & unconditional flocking (`Flocking.lean`)**: Using the continuous piecewise envelope $\mathcal{D}(t)$ interpolating $D_n$ on $[n\bar{\tau}, (n+1)\bar{\tau}]$ and the Lyapunov functional
   $$\mathcal{L}(t) = \mathcal{D}(t) + \frac{e^{-K\bar{\tau}}}{3} \int_0^{2\bar{\tau} R_V^0 + 4 M_X^0 + \max_{s \in [-\bar{\tau}, t]} d_X(s)} \min\left\{e^{-K\bar{\tau}} \min_{\sigma \in [0, r]} \psi(\sigma), \frac{e^{-2K\bar{\tau}}}{\bar{\tau}}\right\} dr,$$
   we prove $\mathcal{L}(t) \le \mathcal{L}(2\bar{\tau})$ for all $t \ge 2\bar{\tau}$. Under lower-envelope divergence, this forces $\sup_{t \ge -\bar{\tau}} d_X(t) \le d^*$ for some $d^* > 0$, yields an explicit $N$-independent decay rate $C = \mathrm{flockingDecayRate}\;\psi\;\bar{\tau}\;d^* > 0$, and establishes
   $$d_V(t) \le D_0 e^{-C(t - 2\bar{\tau})} \quad \forall t \ge -\bar{\tau}, \qquad \lim_{t \to \infty} d_V(t) = 0.$$

## Module Map

- [`Papers/arxiv-2206.11770.lean`](Papers/arxiv_2206_11770/): Root umbrella module re-exporting all submodules.
- [`Papers/arxiv-2206.11770/Defs.lean`](Papers/arxiv_2206_11770/Defs.lean): Core definitions (`influenceSupNorm`, `cuckerSmaleWeight`, `IsDelayedCuckerSmaleSol`, `spaceDiameter`, `velocityDiameter`, `ExhibitsAsymptoticFlocking`, `dirVelWindowMin`, `dirVelWindowMax`, `velStepDiameter`, `initVelRadius`, `initPosBound`, `dirVelDiff`, `psiRunningMin`, `runningSpaceDiamMax`, `psiSub`, `flockingPhi`) and continuity/monotonicity/bound APIs.
- [`Papers/arxiv-2206.11770/Preliminaries.lean`](Papers/arxiv_2206_11770/Preliminaries.lean): Section 2 preliminary estimates (`inner_vel_le_dirVelWindowMax`, `dirVelWindowMin_le_inner_vel`, `velStepDiameter_succ_le`, `norm_vel_le_initVelRadius`, `norm_pos_sub_delayed_le`, `dirVelDiff_le_exp_add_velStepDiameter`, `velStepDiameter_succ_le_exp_velocityDiameter_add`, `velocityDiameter_mul_le_one_sub_integral_flockingPhi_mul`, `velStepDiameter_succ_le_one_sub_exp_mul_integral_flockingPhi_mul`).
- [`Papers/arxiv_2206_11770/Counterexample.lean`](Papers/arxiv_2206_11770/Counterexample.lean): Counterexample showing the necessity of the running-minimum hypothesis (`exists_delayedCuckerSmale_counterexample_unrepaired`) and non-degenerate intended-domain witnesses (`nonMonotoneInfluence`, `isDelayedCuckerSmaleSol_posDelay`).
- [`Papers/arxiv-2206.11770/Flocking.lean`](Papers/arxiv_2206_11770/Flocking.lean): Section 3 Lyapunov construction (`lyapunovVelDiam`, `lyapunovFunctional`, `lyapunovFunctional_le_two_mul`), explicit decay rate (`flockingDecayRate`, `flockingDecayRate_pos`), main theorems (`unconditionalFlocking`, `unconditionalFlocking_of_antitone`), and joint instantiation (`unconditionalFlocking_posDelay_witness`).
- `## Formalization Notes`: Statement discrepancy analysis and counterexample documentation.
