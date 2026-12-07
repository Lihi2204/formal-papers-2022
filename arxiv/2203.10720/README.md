# Linear Convergence of Generalized Proximal Point Algorithms for Monotone Inclusion Problems

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Hui Ouyang, *Linear Convergence of Generalized Proximal Point Algorithms for Monotone Inclusion Problems*, `arXiv:2203.10720v1` (initial arXiv submission March 20, 2022; manuscript dated March 25, 2022).

## Formalization Notes

The notes below record four minor statement discrepancies encountered while formalizing Hui Ouyang, *Linear Convergence of Generalized Proximal Point Algorithms for Monotone Inclusion Problems*, `arXiv:2203.10720v1` (initial arXiv submission March 20, 2022; manuscript dated March 25, 2022, `main.tex`). Each item lists the compiled source location, the mathematical discrepancy, the compiling counterexample on genuine Hilbert-space carriers, and the amended statement proved in Lean.

---

### 1. Fact 2.7 (, `main.tex:350–352`) — Range of $A$ vs. Range of $\mathrm{Id} + A$

- **Compiled source (`arXiv:2203.10720v2`, `main.tex:350–352`)**: Citing `[BC2017, Proposition 23.10]`, Fact 2.7 sets $D := \mathrm{ran}\, A$ and $T = J_A\rvert_D$, and states that $A$ is maximally monotone if and only if $T$ is firmly nonexpansive and $D = \mathcal{H}$.
- **Observation**: Because $J_A = (\mathrm{Id} + A)^{-1}$, the domain of $J_A$ is $\mathrm{ran}(\mathrm{Id} + A)$ rather than $\mathrm{ran}\, A$ (as in Minty's theorem and `[BC2017, Proposition 23.10]`). A maximally monotone operator with full domain and singleton zero set can have bounded proper range $\mathrm{ran}\, A \subsetneq \mathcal{H}$: for example, $A(x) = \{x / (1 + \lvert x \rvert)\}$ on $\mathbb{R}$ is maximally monotone with $\mathrm{dom}\, A = \mathbb{R}$, $\mathrm{zer}\, A = \{0\}$, and single-valued firmly nonexpansive resolvent, while $\mathrm{ran}\, A = (-1, 1) \neq \mathbb{R}$.
- **Lean counterexamples & amended statements** (`Preliminaries.lean`):
  - Counterexamples: `Papers.arxiv_2203_10720.counterexample_fact_cAMaximallymonotone_range` (on $\mathbb{R}$ with singleton zero set) and `Papers.arxiv_2203_10720.counterexample_fact_cAMaximallymonotone_range_hilbert` (on any nontrivial real inner product space).
  - Amended theorems (with $D := \mathrm{ran}(\mathrm{Id} + A)$): `Papers.arxiv_2203_10720.isMaximalMonotone_iff_setResolvent_firmlyNonexpansive_and_range_id_add` and `Papers.arxiv_2203_10720.isMaximalMonotone_iff_isFirmlyNonexpansiveOn_range_id_add`.

---

### 2. Lemma 2.14(i) (, `main.tex:426–430`) — Boundary Case $\lambda = 0$ in the Equality Characterization

- **Compiled source (`arXiv:2203.10720v2`, `main.tex:420–431`, citing `[GuYang2019, Theorem 3.1]`)**: For $u, v \in \mathcal{H}$, $t > 0$ with $\|v\| \le t \|u - v\|$, and $\lambda \in [0, 1]$, Lemma 2.14(i) proves
  $$\|(1 - \lambda) u + \lambda v\|^2 \le \left(1 - \frac{\lambda}{t + 1}\right)^2 \|u\|^2 + \lambda (t^2 + \lambda - 1) \left\|\frac{\sqrt{t}}{1 + t} u - \frac{1}{\sqrt{t}} v\right\|^2$$
  and states that equality holds if and only if $\|v\| = t \|u - v\|$.
- **Observation**: In the proof (`main.tex:442–446`), the gap between the two sides equals $\zeta (t^2 \|u - v\|^2 - \|v\|^2)$ where $\zeta = \frac{\lambda(1 - \lambda)}{t} + \frac{\lambda^2}{1 + t}$. For $\lambda \in (0, 1]$, $\zeta > 0$, so equality indeed holds if and only if $\|v\| = t \|u - v\|$. At the endpoint $\lambda = 0$, however, $\zeta = 0$ and both sides reduce to $\|u\|^2$ for any $u, v$ satisfying $\|v\| \le t \|u - v\|$ (for instance $u \neq 0$, $v = 0$, $t = 1$, where $0 = \|v\| < t \|u - v\| = \|u\|$).
- **Lean counterexample & amended statements** (`Preliminaries.lean`):
  - Counterexample: `Papers.arxiv_2203_10720.counterexample_uvINEQ_eq_at_lambda_zero`.
  - Amended theorems: `Papers.arxiv_2203_10720.norm_convexCombo_sq_eq_iff` (characterizing equality on $[0, 1]$ by $\lambda = 0 \vee \|v\| = t \|u - v\|$) and `Papers.arxiv_2203_10720.norm_convexCombo_sq_eq_iff_of_pos` (characterizing equality on $(0, 1]$ by $\|v\| = t \|u - v\|$).

---

### 3. Proposition 4.5(iii)(b) (, `main.tex:1281–1286`) & Corollary 4.6 (, `main.tex:1336–1381`) — Boundary Values $\rho = 0$ and $\beta_k > 1$

- **Compiled source (`arXiv:2203.10720v2`, `main.tex:1281–1286` and `1336–1381`)**:
  1. In Proposition 4.5(iii)(b), under $\rho := \sup_{k \in \mathbb{N}} \rho_k < 1$, the statement writes $\mathrm{d}^2(x_{k+1}, C) \le \rho^k \left(\rho\,\mathrm{d}^2(x_0, C) + \sum_{i=0}^k \frac{\varepsilon_i}{\rho^i}\right)$ and $\sum_{k \in \mathbb{N}} \frac{\varepsilon_k}{\rho^k} < \infty$.
  2. In Corollary 4.6 (`e_k \equiv 0`, `\eta_k \equiv 0`, related to `[OuyangStabilityKMIterations2022, Theorem 4.9]`), the statement sets $\rho_k := 1 - \beta_k$ where $\beta_k = \frac{\lambda_k(1/\alpha_k - \lambda_k)}{\gamma_k^2}$ and asserts $\rho_k \in [0, 1]$ for all $k \in \mathbb{N}$; line `1365` deduces $1 - \beta_k \ge 0$ from $0 \le \mathrm{d}^2(x_{k+1}, C) \le (1 - \beta_k)\,\mathrm{d}^2(x_k, C)$.
- **Observation**:
  1. In Proposition 4.5(iii)(b), $\rho = 0$ can occur under all standing assumptions when $\beta_k = 1$ for every $k$: on $\mathbb{R}$ with $T_k \equiv 0$ ($\frac{1}{2}$-averaged, $C = \{0\}$), $\lambda_k \equiv 1$, $\gamma_k \equiv 1$, $\delta_k \equiv 1$, $\tau = 1/2$, $x_0 = 0$, and a single perturbation $\eta_1 = 1/2$, $e_1 = 1$, one has $\rho_k \equiv 0$, $\rho = 0 < 1$, $\varepsilon_1 = 1/4 > 0$, and $\mathrm{d}^2(x_2, C) = 1/4 > 0$, while $\varepsilon_1 / \rho^1$ divides by zero. (Note that in Section 5.2 Theorem 5.12(iii), $\gamma_k = 1 + \kappa / c_k > 1$ forces $\beta_k < 1$ and $\rho > 0$ automatically, so Theorem 5.12(iii)(b) is unaffected.)
  2. In Corollary 4.6, when $x_k \in C$, $\mathrm{d}^2(x_k, C) = 0$, so $0 \le (1 - \beta_k)\,\mathrm{d}^2(x_k, C)$ does not constrain the sign of $1 - \beta_k$. Specifically, if $B[\bar{x}; \delta_k] \subseteq C$, any $\gamma_k > 0$ satisfies $\mathrm{d}(x, C) = 0 \le \gamma_k \|x - T_k x\|$ on $B[\bar{x}; \delta_k]$: on $\mathbb{R}$ with $C = [-2, 2]$, $T_k = P_C$ ($\frac{1}{2}$-averaged), $\lambda_k \equiv 1$, $\bar{x} = 0$, $\delta_k \equiv 1$, $\gamma_k \equiv 1/2$, and $x_0 = 0$, all hypotheses of Corollary 4.6(i)–(ii) hold while $\beta_k = 4 > 1$ and $\rho_k = 1 - \beta_k = -3 \notin [0, 1]$. Conversely, whenever $B[\bar{x}; \delta_k] \not\subseteq C$, choosing $z \in B[\bar{x}; \delta_k] \setminus C$ yields $\mathrm{d}(z, C) > 0$ and forces $\beta_k \le 1$.
- **Lean counterexamples & amended statements** (`KrasnoselskiiMann.lean`):
  - Counterexamples: `Papers.arxiv_2203_10720.counterexample_prop_Tkdistlinear_rho_zero` and `Papers.arxiv_2203_10720.counterexample_cor_Tkdistlinear_beta_gt_one`.
  - Amended Proposition 4.5(iii)(b): `Papers.arxiv_2203_10720.infDist_sq_le_pow_sup_kmPiecewiseRho_divFree` (division-free bound $\rho^{k+1}\mathrm{d}^2(x_0, C) + \sum_{i=0}^k \rho^{k-i}\varepsilon_i$ valid for all $\rho \in [0, 1)$), `Papers.arxiv_2203_10720.infDist_sq_le_pow_sup_kmPiecewiseRho_of_pos`, and `Papers.arxiv_2203_10720.convergesRLinearlyTo_infDist_sq_of_pos_sup_kmPiecewiseRho` (for $\rho \in (0, 1)$).
  - Amended Corollary 4.6: `Papers.arxiv_2203_10720.kmBeta_le_one_of_not_closedBall_subset` (showing $B[\bar{x}; \delta_k] \not\subseteq C \Rightarrow \beta_k \le 1$), `Papers.arxiv_2203_10720.exact_km_infDist_le_and_exists_tendsto_of_kmBeta_le_one` and `Papers.arxiv_2203_10720.exact_km_exists_convergesRLinearlyTo_of_kmBeta_le_one` (under $\forall k,\, \beta_k \le 1$), and `Papers.arxiv_2203_10720.exact_km_infDist_le_max_and_exists_tendsto` and `Papers.arxiv_2203_10720.exact_km_exists_convergesRLinearlyTo_max` (unconditional formulations using $\max(1 - \beta_k, 0)$).

---

### 4. Proposition 5.8(i) (, `main.tex:1674–1695`, proof line `1712`) — Limit Point in Non-Singleton $\mathrm{zer}\, A$

- **Compiled source (`arXiv:2203.10720v2`, `main.tex:1674–1717`)**: Assuming $\mathcal{H} = \mathbb{R}^n$, $\bar{x} \in \mathrm{zer}\, A$, and metric subregularity of $A$ at $\bar{x}$ for $0 \in A\bar{x}$ with constant $\kappa > 0$, Proposition 5.8(i) asserts that under $\sum_{k \in \mathbb{N}} \eta_k \|e_k\| < \infty$, $\eta_k \varepsilon_k \to 0$, $\|e_k\| \le \varepsilon_k \|x_k - x_{k+1}\|$, $\liminf_{k \to \infty} c_k > 0$, and $0 < \liminf_{k \to \infty} \lambda_k \le \limsup_{k \to \infty} \lambda_k < 2$, the sequence eventually satisfies the linear contraction bound of Theorem 5.6(i) with modulus $\kappa$. In line `1712`, the proof invokes Corollary 5.5 to claim $x_k \to \bar{x}$.
- **Observation**: Corollary 5.5 guarantees convergence to *some* zero $x^* \in \mathrm{zer}\, A$, which coincides with $\bar{x}$ in Proposition 5.8(ii) (where $\mathrm{zer}\, A = \{\bar{x}\}$) but need not equal $\bar{x}$ when $\mathrm{zer}\, A$ has multiple points. On $\mathbb{R}$ (and on `EuclideanSpace ℝ (Fin 1)`), the continuous monotone map
  $$f(x) = \begin{cases} x - 1 & \text{if } x \ge 1, \\ 0 & \text{if } \lvert x \rvert < 1, \\ -(x + 1)^2 & \text{if } x \le -1 \end{cases}$$
  defines a maximally monotone operator $A(x) = \{f(x)\}$ with $\mathrm{zer}\, A = [-1, 1]$ that is metrically subregular at $\bar{x} = 1$ ($\kappa = 1$, $\delta = 1/2$), while exact PPA ($c_k \equiv 1$, $\lambda_k \equiv 1$, $e_k \equiv 0$, $\eta_k \equiv 0$) started at $x_0 = -2$ converges sublinearly to $-1 \in \mathrm{zer}\, A$ with
  $$\frac{\|x_{k+1} - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|}{\|x_k - P_{\mathrm{zer}\, A}(J_{c_k A} x_k)\|} = \frac{-1 - x_{k+1}}{-1 - x_k} = \frac{1}{1 + (-1 - x_{k+1})} \longrightarrow 1.$$
- **Lean counterexamples & amended statements** (`LinearConvergenceGPPA.lean`):
  - Counterexamples: `Papers.arxiv_2203_10720.counterexample_prop_JckAMetricSub_non_singleton` (on $\mathbb{R}$) and `Papers.arxiv_2203_10720.counterexample_prop_JckAMetricSub_euclidean` (on `EuclideanSpace ℝ (Fin 1)`).
  - Unconditional Proposition 5.8(ii) ($\mathrm{zer}\, A = \{\bar{x}\}$): `Papers.arxiv_2203_10720.gppa_finiteDimensional_qLinear_of_metricSub_singleton`, `Papers.arxiv_2203_10720.gppa_finiteDimensional_convergesQLinearlyTo_of_metricSub_singleton`, and `Papers.arxiv_2203_10720.gppa_finiteDimensional_convergesRLinearlyTo_of_metricSub_singleton`.
  - Amended Proposition 5.8(i): `Papers.arxiv_2203_10720.gppa_finiteDimensional_qLinear_of_metricSub_at_point` (when $x_k \to \bar{x}$) and `Papers.arxiv_2203_10720.gppa_finiteDimensional_qLinear_of_forall_zeroSet_metricSub` (when $A$ is metrically subregular at every point of $\mathrm{zer}\, A$).

## Source & Attribution

- **Title**: *Linear Convergence of Generalized Proximal Point Algorithms for Monotone Inclusion Problems*
- **Author(s)**: Hui Ouyang
- **Copyright**: Copyright © 2022 Hui Ouyang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.10720 (`arXiv:2203.10720v2`, submitted 2022-03-20, manuscript dated March 25, 2022); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every formalizable definition, fact, lemma, proposition, theorem, corollary, example, and rate-comparison remark in Sections 1–5 of `arXiv:2203.10720v2` is formalized under standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound` only, with no external megatheorems, open-conjecture hypotheses, or unformalized sections).

All results are formulated on general real inner product and Hilbert spaces `{H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]` (with finite-dimensional specializations strictly restricted to Proposition 5.8 and Example 3.9 where the source sets $\mathcal{H} = \mathbb{R}^n$ or $\mathbb{R}$) inside `namespace Papers.arxiv_2203_10720`. Section 6 of the manuscript summarizes the paper's results and records the open question (Question 3.8, formalized as the Hilbert-space equivalence reduction `isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp`) of whether metric subregularity at a singleton zero implies Lipschitz continuity of the inverse at zero on general Hilbert spaces.

## Module Overview

| Paper section (`main.tex`) | Lean module | Contents |
|:--- |:--- |:--- |
| Section 1 & Section 2 (`main.tex:195–556`) | `Papers/arxiv_2203_10720/Preliminaries.lean` | $R$-linear and $Q$-linear convergence rates (`Optimization.ConvergesRLinearlyTo`, `ConvergesQLinearlyTo`), exact and inexact relaxed operator steps (`krasnoselskiiAvg`, `inexactRelaxedStep`), Fact 2.3, Lemma 2.4, maximal monotonicity and resolvent characterizations (Fact 2.7, Lemma 2.8, Fact 2.9, Fact 2.10, Fact 2.11), rational rate identities (Fact 2.12, Corollary 2.13), convex-combination norm bounds (Lemma 2.14), and Cauchy-product series bounds (Lemma 2.16). |
| Section 3 (`main.tex:560–1105`) | `Papers/arxiv_2203_10720/MetricalSubregularity.lean` | Closed-ball metric subregularity at zero (`IsSubregularAtZeroOnBall`, Definition 3.1), resolvent equivalence (Fact 3.2), proximal distance contraction (Lemma 3.3), relaxed-resolvent upper contraction bounds (`subregUpperRho`, Theorem 3.4, Remark 3.5), inverse Lipschitz continuity at zero (`IsInvLipschitzAtZeroOnBall`, Definition 3.6, Fact 3.7), Hilbert-space reduction of Question 3.8 (`isMetricallySubregularAt_iff_isInvLipschitzAtZeroPos_iff_imp`), continuous monotone real functions (Example 3.9), and optimal contraction bounds (`optimalRho`, Theorem 3.10, Remark 3.11, Theorem 3.12). |
| Section 4 (`main.tex:1114–1382`) | `Papers/arxiv_2203_10720/KrasnoselskiiMann.lean` | Inexact non-stationary Krasnosel'skiĭ–Mann scheme (`nonstationaryInexactKM`), quasi-Fejér boundedness and residual summability (Fact 4.1), squared-distance recurrence (Lemma 4.2), ball invariance and distance-square summability (Lemma 4.3), step-difference $\ell^2$-summability (Proposition 4.4), and inexact/exact $R$-linear convergence under metric subregularity of $\mathrm{Id} - T_k$ (Proposition 4.5, Corollary 4.6). |
| Section 5.1 (`main.tex:1388–1583`) | `Papers/arxiv_2203_10720/AuxiliaryGPPA.lean` | Generalized proximal point iteration (`gppaIter`), exact PPA and exact GPPA local/tail $R$-linear convergence (Proposition 5.1), resolvent-residual and step-difference $\ell^2$-summability and scaled residual vanishing (Corollary 5.2), existence and vanishing of $\lim_{k \to \infty} \|x_k - J_{c_k A} x_k\|$ under $\sum_k \lvert 1 - c_{k+1}/c_k \rvert < \infty$ (Proposition 5.3), and weak convergence to $\mathrm{zer}\, A$ on real Hilbert spaces (Theorem 5.4, Corollary 5.5). |
| Section 5.2 (`main.tex:1589–1893`) | `Papers/arxiv_2203_10720/LinearConvergenceGPPA.lean` | Inexact GPPA $Q$-linear and $R$-linear convergence under metric subregularity (Theorem 5.6, Remark 5.7, Proposition 5.8), under inverse Lipschitz continuity at zero (Theorem 5.9, Proposition 5.10, Remark 5.11), and without singleton-zero assumptions via non-stationary KM theory (Theorem 5.12). |
| Joint non-vacuity (`main.tex:1589–1893`) | `Papers/arxiv_2203_10720/NonVacuity.lean` | Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ (`lp (fun _ : ℕ ↦ ℝ) 2`) witnesses with non-stationary $c_k$, non-stationary $\lambda_k$, and nonzero step errors $e_k \neq 0$ jointly instantiating both the singleton-zero $Q$-linear theorems and the non-singleton-zero $R$-linear Theorem 5.12. |
| Paper umbrella | `Papers/arxiv_2203_10720.lean` | Public re-export of all six submodules. |
