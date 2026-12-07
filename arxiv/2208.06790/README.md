# Hybrid Explicit-Implicit Learning for Multiscale Problems with Time-Dependent Source

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng Zhang, *Hybrid explicit-implicit learning for multiscale problems with time dependent source* (`arXiv:2208.06790v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, and Zecheng Zhang, *Hybrid explicit-implicit learning for multiscale problems with time dependent source* (`paper17.tex`, `arXiv:2208.06790v1`). Each substantive discrepancy is accompanied by a compiling counterexample in [`BenchmarksAndErrata.lean`](Papers/arxiv_2208_06790/BenchmarksAndErrata.lean) and its sharp corrected statement in the main formalization.

### 1. Non-Negativity vs. Strict Positivity of the Strengthened Cauchy–Schwarz Constant (Section 3, Lemma 3.1, Eq. (3.3), `paper17.tex` line 412)

- **Source statement**: For finite-dimensional subspaces $V_{H,1}$ and $V_{H,2}$ with trivial intersection $V_{H,1} \cap V_{H,2} = \{0\}$, Eq. (3.3) in Lemma 3.1 writes
  $$0 < \gamma := \sup_{v_1 \in V_{H,1},\, v_2 \in V_{H,2}} \frac{(v_1, v_2)}{\|v_1\| \|v_2\|} < 1.$$
- **Note**: When $V_{H,1}$ and $V_{H,2}$ are mutually orthogonal ($V_{H,1} \perp V_{H,2}$), every inner product $(v_1, v_2)$ vanishes and $\gamma = 0$, so the strict lower bound $0 < \gamma$ fails.
- **Counterexample**: [`errata_scs_zero_on_orthogonal_split`](Papers/arxiv_2208_06790/BenchmarksAndErrata.lean) constructs the orthogonal coordinate-axis subspaces $V_1 = \mathbb{R} e_0$ and $V_2 = \mathbb{R} e_1$ in $\mathbb{R}^2$ with $f = \mathrm{id}$, satisfying $V_1 \oplus V_2 = \mathbb{R}^2$, $V_1 \cap V_2 = \{0\}$, $\dim V_1 = \dim V_2 = 1$, and $(f(v), v) > 0$ for all $v \neq 0$, yet $\gamma = 0$.
- **Formalization**: [`strengthenedCauchySchwarz_bounds`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean) establishes $0 \le \gamma < 1$ in general, with $0 < \gamma \iff \neg(V_1 \le V_2^\perp)$.

### 2. Spurious $\gamma$ Factor on the Source Term and Telescoping Constants in Appendix A (Appendix A Case II, `paper17.tex` lines 880, 916, and 928–952)

- **Source statement**: In Appendix A Case II (`paper17.tex` line 880), the source-residual inner product is estimated by
  $$(g_{w_1}(x, t^n) - g_{w_2}(x, t^n), r^{n+1} - r^n) \leq \gamma \|g_{w_1}(x, t^n) - g_{w_2}(x, t^n)\| \|r^{n+1} - r^n\|,$$
  which propagates into the $\frac{\gamma^2 \Delta t}{1 - \gamma}$ coefficients in Eq. (A.8) (`paper17.tex` line 916) and the energy bound (lines 948–951). Additionally, dividing by $\gamma$ in lines 928–942 requires $0 < \gamma$ and omits a factor of $2$ in the telescoping sum from line 927 to line 928.
- **Note**: Since $g_{w_1}(x, t^n) - g_{w_2}(x, t^n)$ does not lie in $V_{H,1}$ or $V_{H,2}$, only the standard Cauchy–Schwarz inequality $(u, v) \le \|u\|\|v\|$ (with constant $1$, not $\gamma < 1$) applies. When $0 < \gamma < 1$ and $g_{w_1} \neq g_{w_2}$, the $\gamma^2$-weighted bound in line 948 can fail even when the CFL condition holds strictly.
- **Counterexample**: [`errata_appendix_spurious_gamma_factor`](Papers/arxiv_2208_06790/BenchmarksAndErrata.lean) exhibits the non-orthogonal splitting $V_1 = \mathbb{R}(1, 0)$ and $V_2 = \mathbb{R}(\frac{1}{10}, 1)$ in $\mathbb{R}^2$ ($0 < \gamma = 1/\sqrt{101} < 1$) with $f = \mathrm{id}$ and $\Delta t = 1/2$, satisfying $V_1 \oplus V_2 = \mathbb{R}^2$, $(f(v), v) > 0$ for all $v \neq 0$, and $\Delta t = \frac{1}{2} < 1 - \gamma = (1 - \gamma)\left(\sup_{v_2 \in V_2} \frac{\|v_2\|_a^2}{\|v_2\|^2}\right)^{-1}$, yet for constant source $g_{w_1} = (1, 0)$ and zero source $g_{w_2} = 0$ at $n = 1$,
  $$\|r^2\|_a^2 > \frac{\gamma \Delta t}{1 - \gamma} \|g_{w_1}(t^1) - g_{w_2}(t^1)\|^2 + \frac{2 \gamma^2 \Delta t}{1 - \gamma} \|g_{w_1}(t^1) - g_{w_2}(t^1)\|^2.$$
- **Formalization**: Using standard Cauchy–Schwarz gives the $\gamma$-free source coefficient $\frac{\Delta t}{1 - \gamma}$ in [`peDiff_telescoped_energy_bound`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean) and $\frac{2 \Delta t}{1 - \gamma}$ in [`peDiff_energySeminorm_sq_le`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean). Combining coercivity of $a$ on $V_{H,1} \oplus V_{H,2}$ with $(1 - \gamma)(\|r_1^m\|^2 + \|r_2^m\|^2) \le \|r^m\|^2$ yields [`peDiff_component_norm_sq_le`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean), valid uniformly for all $\gamma \in [0, 1)$ (including $\gamma = 0$).

### 3. Space-Time $L^2([0, T])$ vs. Pointwise-in-Time Source Topology in Appendix A (Appendix A, `paper17.tex` line 668)

- **Source statement**: Appendix A defines the solution operator as
  $$h_2 : (L^2(\Omega \times [0, T], \mathbb{R}), \|\cdot\|_{L^2}) \to (H^1(\Omega), \|\cdot\|_{H^1}), \quad g_w(x, t) \mapsto \{u_H(x, t^n)\}_{n=1}^N$$
  and states in Lemma A.1 (Eq. (A.1), `paper17.tex` line 681) that $h_2$ is continuous with respect to $g_w(x, t)$.
- **Note**: Because the Backward Euler and partially explicit schemes sample $g_w(\cdot, t^n)$ at discrete time nodes $t^n = n \Delta t$, narrow temporal spikes supported around $t^1 = \Delta t$ can have arbitrarily small $L^2([0, T])$ norm while keeping $g_w(\cdot, t^1)$ fixed, making $h_2$ discontinuous in the temporal $L^2([0, T])$ topology even on continuous sources.
- **Counterexample**: [`errata_spacetime_l2_discontinuity`](Papers/arxiv_2208_06790/BenchmarksAndErrata.lean) defines continuous tent-spike sources `tentSpikeSource m t = max 0 (1 - (m + 1) * |t - 1|)` satisfying $\int_0^2 (\mathrm{tentSpikeSource}\,m\,t)^2\,dt \to 0$ as $m \to \infty$, while on $V_H = \mathbb{R}$ with $f = \mathrm{id}$, $\Delta t = 1$, and $u^0 = 0$, the Backward Euler step at $t^1 = 1$ equals $1/2$ for every $m$ versus $0$ for the zero source.
- **Formalization**: [`continuous_solutionMap_h2`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean) proves continuity of $h_2$ with respect to the discrete time-slice norm on $(g(t^1), \dots, g(t^N))$, and [`continuous_solutionMap_h2_continuousTime`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean) deduces continuity on $C([0, T], H)$.

### 4. Minor Notation and Boundary Notes

- **POD minimization summation index (Section 3, Eq. (3.1), `paper17.tex` line 343)**: The display writes $\sum_{i=1}^l \langle x_j, y_l \rangle_{l^2} y_l$, repeating the upper limit $l$ in place of the summation variable $i$; [`coarseSnapshotMatrix_pod_optimal`](Papers/arxiv_2208_06790/PodAndHybrid.lean) formalizes the intended sum over $i \in \{1, \dots, l\}$.
- **Oversampled multiplier spaces (Section 2.1.1, `paper17.tex` lines 276 and 304)**: Multipliers are written in $V_{\mathrm{aux}}$ and $V_{\mathrm{aux},2}$ while constraints in lines 279 and 306–308 act on an oversampled domain $K_i^+$; [`IsCemSaddleSolution`](Papers/arxiv_2208_06790/MultiscaleSpaces.lean) and [`IsSecondSubspaceSaddleSolution`](Papers/arxiv_2208_06790/MultiscaleSpaces.lean) parameterize by arbitrary oversampled auxiliary subspaces $V_{\mathrm{aux},\mathrm{ov}} \le V_{\mathrm{ov}}$ and $V_{\mathrm{aux},2,\mathrm{ov}} \le V_{\mathrm{ov}}$.
- **Nonempty parameter domain for supremum error (Section 3, Theorem 3.3, `paper17.tex` line 451)**: Writing $\sup_{w \in W} \|\hat{h}(w) - h(w)\|_{l_\infty} < \varepsilon$ implicitly assumes $W \neq \emptyset$ (since $\sup \emptyset = 0$); [`generalization_error_of_training_cover`](Papers/arxiv_2208_06790/ApproximationAndGeneralization.lean) proves the pointwise bound $\forall w \in W$ for arbitrary compact $W$ and the strict `sSup` bound under `W.Nonempty`.

## Source & Attribution

- **Title**: *Hybrid explicit-implicit learning for multiscale problems with time dependent source*
- **Author(s)**: Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, Zecheng Zhang
- **Copyright**: Copyright © 2022 Yalchin Efendiev, Wing Tat Leung, Wenyuan Li, Zecheng Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.06790 (`arXiv:2208.06790v1`); DOI: https://doi.org/10.1016/j.cnsns.2022.107081
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, construction, intermediate lemma, theorem, and proof in `paper17.tex` (`arXiv:2208.06790v1`, Sections 2–4 and Appendix A) is formalized and verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).
- Numerical simulation tables and empirical plots in Section 4 (training/testing sample error curves $e_1, e_2$ and average percentages $e_3, e_4$) are computational experiments rather than theorems; the formalization defines the exact error functionals `relErrorPercent` ($e_1, e_2, e_3, e_4$), the SELU activation regularity properties, and the exact 4-parameter and 10-parameter well-source families.
- Three statement discrepancies in `arXiv:2208.06790v1` (Lemma 3.1 Eq. (3.3) and Appendix A Lemma A.1) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2208_06790.lean`](Papers/arxiv_2208_06790/) | Root export module importing all paper components |
| [`Defs.lean`](Papers/arxiv_2208_06790/Defs.lean) | Weak parabolic formulation (Section 2, Eqs. (2.1)–(2.3)), Example 1 (heat-equation Fréchet variational derivative and Neumann integration by parts), finite element and Backward/Forward Euler schemes (Eqs. (2.4)–(2.6)), direct-sum projections on $V_H = V_{H,1} \oplus V_{H,2}$, partially explicit scheme (Eqs. (2.7)–(2.8)), energy seminorm $\Vert u \Vert_a$, and explicit-subspace Rayleigh quotient supremum (Lemma 3.1, Eq. (3.4)) |
| [`MultiscaleSpaces.lean`](Papers/arxiv_2208_06790/MultiscaleSpaces.lean) | Section 2.1.1 CEM multiscale space $V_{\mathrm{cem}} = V_{H,1}$ and second multiscale space $V_{H,2}$ (Eqs. (2.9)–(2.12)), saddle-point well-posedness and constrained energy minimization, direct-sum disjointness $V_{\mathrm{cem}} \cap V_{H,2} = \{0\}$, strengthened Cauchy–Schwarz bound $\gamma < 1$ (Eq. (3.3)), and a concrete 3D non-orthogonal multiscale witness ($0 < \gamma < 1$) |
| [`PodAndHybrid.lean`](Papers/arxiv_2208_06790/PodAndHybrid.lean) | Training snapshot matrix $S$, SVD factorization and POD best-rank-$l$ optimality (Eq. (3.1)), reduced POD coordinates $(P^T P)^{-1} P^T u$ (Eq. (3.2)), target parameter-to-POD trajectory map $h : W \to \mathbb{R}^{l(N-1)}$, feedforward network space $\mathcal{N}_{k,D}^\sigma$, hybrid learned trajectory $u_{H,l}$, and percentage relative errors $e_1, e_2, e_3, e_4$ |
| [`StabilityAndContinuity.lean`](Papers/arxiv_2208_06790/StabilityAndContinuity.lean) | Appendix A (Lemma A.1, Eq. (A.1)) Case I (Eq. (A.2)) and Case II (Eqs. (A.7)–(A.8)) stability estimates, discrete and continuous-in-time solution continuity, and Lemma 3.1 continuity of $h = \mathcal{P} \circ h_2 \circ h_1$ |
| [`ApproximationAndGeneralization.lean`](Papers/arxiv_2208_06790/ApproximationAndGeneralization.lean) | Section 3 Universal Approximation in $\mathcal{N}_{k,D}^\sigma$ (Theorem 3.1, general and SELU-specialized), $\varepsilon / 3$ approximation of $h$ (Theorem 3.2), uniform-continuity training-cover generalization error bound $< \varepsilon$ (Theorem 3.3), exact POD subspace recovery, and joint intended-domain satisfiability |
| [`BenchmarksAndErrata.lean`](Papers/arxiv_2208_06790/BenchmarksAndErrata.lean) | SELU activation regularity, Section 4 4-parameter ($[1, 10]^4$) and 10-parameter ($[1, 20]^{10}$) well-source families, and compiling counterexamples backing `## Formalization Notes` |
