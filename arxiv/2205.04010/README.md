# Formalization of `arXiv:2205.04010v1`: The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of the mathematical system model, estimation and detection derivations, single-NLoS closed-form global optimization, and multiple-NLoS successive convex approximation (SCA) theory in Shihang Lu, Fan Liu, and Lajos Hanzo, *"The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction"* (`arXiv:2205.04010v1`, IEEE Transactions on Vehicular Technology, DOI `10.1109/TVT.2022.3210307`).

## Verification Scope

All definitions, propositions, lemmas, theorems, extremal benchmarks, and formalization-note counterexamples in `Papers/arxiv_2205_04010/` are formalized inside `namespace Papers.arxiv_2205_04010` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms. Section IV of the source paper also presents Monte Carlo numerical simulation plots (`Figs. 2–4`); those empirical simulation figures are outside the mathematical theorem scope, whereas the deterministic Sensing-Centric (`SC`) and Communication-Centric (`CC`) extremal designs and SCA iteration properties analyzed in Section IV are proved in full.

## Module Structure

- [`Papers/arxiv_2205_04010.lean`](Papers/arxiv_2205_04010/): Top-level re-export umbrella for `Papers.arxiv_2205_04010`.
- [`Papers/arxiv_2205_04010/SignalModel.lean`](Papers/arxiv_2205_04010/SignalModel.lean): Uniform linear array (ULA) transmit/receive steering vectors and spatial path correlation $b$, sensing echo model, clutter-plus-noise covariance $\boldsymbol{\Sigma}_c$, SCNR and global MVDR receive beamformer optimality (Eqs. (3)–(5), `scnr_le_scnr_mvdrBeamformer`), Rician fading MISO communication channel, phase-aligned transmit precoding (Eqs. (8), (18), `commSnr_alignedPrecoder`), Bayesian LMMSE reflection estimator and ridge-regression optimality (Eq. (11), `lmmseEstimator_minimizes_ridge`), and Neyman–Pearson $\chi_2^2$ target detector threshold and detection probability monotonicity (Eqs. (13)–(15), `detectionProb_strictAntiOn_ratio`).
- [`Papers/arxiv_2205_04010/ProblemFormulation.lean`](Papers/arxiv_2205_04010/ProblemFormulation.lean): Estimated sensing SCNR $\mathrm{SCNR}_{\mathrm{est}}(\mathbf{p})$ (Eq. (12)), power-budget tightness at optimality (`exists_tight_power_budget`, equivalence of `(P1)` in Eqs. (16a)–(16c), `(P2)` in Eqs. (17a)–(17c), and `(P3)` in Eq. (19)), Sensing-Centric (`SC`) maximum SCNR threshold $\Gamma_T = P_T \gamma_0$ (`estimatedScnr_scAllocation`, `nonempty_feasibleP3_iff`), and Communication-Centric (`CC`) Cauchy–Schwarz upper bound (`commAmplitudeObj_sq_le_ccBound`, `commAmplitudeObj_ccAllocation`).
- [`Papers/arxiv_2205_04010/SingleNLoS.lean`](Papers/arxiv_2205_04010/SingleNLoS.lean): Exact Sherman–Morrison rank-one inversion of $[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}) + \mathbf{I}_{N_R}]^{-1}$ for $K = 2$ (Eqs. (20a)–(20c) and Eq. (21)), equivalence of the SCNR constraint with the quadratic inequality $h(p_1) \le 0$ (Eq. (22)) and root interval $0 \le p_1 \le \min\{P_A, P_T\}$ (Eq. (23), `singleNLoSScnr_iff_quadPoly_nonpos`, `quadPoly_nonpos_iff_le_rootPA`), concavity of $f(p_1)$ with stationary point $P_B$ (Eq. (24), `concaveOn_singleNLoSObj`, `singleNLoSObj_le_rootPB`), and global optimality of $\mathbf{p}^\star = [P_T - \min\{P_A, P_B\}, \min\{P_A, P_B\}]$ (Eq. (25), `singleNLoSOptimalAlloc_isMaxOn`).
- [`Papers/arxiv_2205_04010/MultipleNLoS.lean`](Papers/arxiv_2205_04010/MultipleNLoS.lean): Convexity of $g(\mathbf{p}_c) = \mathrm{re}(\mathbf{b}^H(\theta_0)[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0))$ (`convexOn_nlosInvQuadForm`), exact gradient $\nabla g(\mathbf{p}_c^r)$ and global first-order Taylor minorization $g_{lb}(\mathbf{p}_c) \le g(\mathbf{p}_c)$ (Eq. (26), `nlosInvQuadFormLowerBound_le`), inner-approximation feasibility, convexity, self-feasibility, and monotone objective improvement of SCA subproblem `(P4)` (Eq. (27)) in Algorithm 1 (`IsFeasibleP4.toP3`, `convex_isFeasibleP4`, `IsFeasibleP3.self_isFeasibleP4`, `sca_step_monotone`), joint non-vacuity witness (`exists_nondegenerate_isac_instance`), and verified formalization-note counterexamples (`## Formalization Notes`).

## Formalization Notes

The notes below record mathematical and notational discrepancies identified in the compiled LaTeX source (`arxiv_paper.tex`) of Shihang Lu, Fan Liu, and Lajos Hanzo, *"The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction"* (`arXiv:2205.04010v1`, DOI `10.1109/TVT.2022.3210307`), together with compiling counterexamples and adjusted formulations in `Papers/arxiv_2205_04010/`.

### 1. Missing Channel-Gain Factor $\gamma_k$ in the Gradient of $g(\mathbf{p}_c^r)$ (Section III-C, Unnumbered Gradient Prose Following Eq. (26), Lines 505–508)

- **Source claim (`arxiv_paper.tex`, lines 504–508)**: Following Eq. (26), for $g(\mathbf{p}_c) = \mathbf{b}^H(\theta_0)[\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) + \mathbf{I}_{N_R}]^{-1}\mathbf{b}(\theta_0)$ with $\boldsymbol{\Sigma}_{\mathrm{est}}(\mathbf{p}_c) = \sum_{k=1}^{K-1} p_k \gamma_k \mathbf{b}(\theta_k)\mathbf{b}^H(\theta_k)$, the $k$-th entry of $\nabla g(\mathbf{p}_c^r)$ is written as
  $$[\nabla g(\mathbf{p}_c^r)]_k = -\mathbf{b}^H(\theta_0)\left[\boldsymbol{\Sigma}_{\mathrm{est}}^r + \mathbf{I}_{N_R}\right]^{-1}\mathbf{B}_k\left[\boldsymbol{\Sigma}_{\mathrm{est}}^r + \mathbf{I}_{N_R}\right]^{-1}\mathbf{b}(\theta_0),$$
  omitting the multiplicative factor $\gamma_k$ arising from $\partial \boldsymbol{\Sigma}_{\mathrm{est}} / \partial p_k = \gamma_k \mathbf{b}(\theta_k)\mathbf{b}^H(\theta_k)$.
- **Note**: Without $\gamma_k$, the first-order surrogate $g_{lb}^{\mathrm{paper}}(\mathbf{p}_c) = g(\mathbf{p}_c^r) + (\nabla g^{\mathrm{paper}}(\mathbf{p}_c^r))^T(\mathbf{p}_c - \mathbf{p}_c^r)$ does not satisfy the global lower-bound inequality $g(\mathbf{p}_c) \ge g_{lb}(\mathbf{p}_c)$ in Eq. (26) whenever $\gamma_k < 1$ and $p_k < p_k^r$.
- **Compiling counterexample**: `Papers.arxiv_2205_04010.errata_unscaled_gradient_counterexample` (`Papers/arxiv_2205_04010/MultipleNLoS.lean`) instantiates $N_R = 1$, $K = 2$, $\gamma = [1, 1/2]$, $\theta = [0, 0]$, $\mathbf{p}_c^r = [2]$, and $\mathbf{p}_c = [1]$, yielding $g(\mathbf{p}_c) = 2/3 < 3/4 = g_{lb}^{\mathrm{paper}}(\mathbf{p}_c)$.
- **Formalization**: Including the factor $\gamma_{i+1}$ in `nlosInvQuadFormGrad` restores the exact chain-rule gradient and the global minorization $g_{lb}(\mathbf{p}_c) \le g(\mathbf{p}_c)$ proved in `nlosInvQuadFormLowerBound_le`.

### 2. Missing Complex Conjugation in Coherent Phase Alignment (Section III-A, Eq. (18), Lines 394–398)

- **Source claim (`arxiv_paper.tex`, lines 394–398)**: In Eq. (18), column $k$ of the precoder $\mathbf{F}$ carries the phase factor $e^{-j g_k}$, and line 398 sets $g_k = \angle(\alpha_k s_k)$ (corresponding to $e^{-j g_k} = \frac{\overline{\alpha_k s_k}}{|\alpha_k s_k|}$).
- **Note**: Because $\mathbf{h}^H$ conjugates $\mathbf{h}$, the $k$-th NLoS path contributes $\overline{\alpha_k} e^{-j g_k} s_k$ to $\mathbf{h}^H \mathbf{F}\mathbf{s}$. Using $e^{-j\angle(\alpha_k s_k)}$ produces $\overline{\alpha_k} e^{-j g_k} s_k = \frac{\overline{\alpha_k}^2 |s_k|^2}{|\alpha_k s_k|}$, which fails to cancel the phase of $\overline{\alpha_k}$ when $\alpha_k \notin \mathbb{R}_{\ge 0}$.
- **Compiling counterexample**: `Papers.arxiv_2205_04010.errata_phase_compensation_counterexample` (`Papers/arxiv_2205_04010/MultipleNLoS.lean`) takes $\alpha_k = i$ and $s_k = 1$, giving $\mathrm{re}(\overline{\alpha_k} e^{-j\angle(\alpha_k s_k)} s_k) = -1 < 1 = \mathrm{re}(\overline{\alpha_k} e^{-j\angle(\overline{\alpha_k} s_k)} s_k)$.
- **Formalization**: Setting $g_k = \angle(\overline{\alpha_k} s_k)$, i.e., $e^{-j g_k} = \frac{\alpha_k}{|\alpha_k|}\frac{\overline{s_k}}{|s_k|}$ (`unitPhaseAlign (starRingEnd ℂ (α k) * s k)` in `alignedPrecoder`, `Papers/arxiv_2205_04010/SignalModel.lean`), achieves constructive phase alignment $|\alpha_k||s_k|$ (`commSnr_alignedPrecoder`).

### 3. Target vs. Path Index in the Zero-Forcing Beamforming Prose (Section III-A, Prose Following Eq. (18), Line 403)

- **Source claim (`arxiv_paper.tex`, line 403)**: The prose following Eq. (18) writes $\mathbf{a}^H(\theta_0)\mathbf{f}_k = 0$ ($k \ne 0$) where the intended zero-forcing orthogonality across all $K$ paths is $\mathbf{a}^H(\theta_k)\mathbf{f}_j = \delta_{kj}$ ($k \ne j$).
- **Formalization**: Formalized with the full path-orthogonality hypothesis `∀ k j : Fin K, star (txSteeringVec N_T (θ k)) ⬝ᵥ (fun m ↦ F₀ m j) = if k = j then 1 else 0` in `alignedPrecoder_beam_gain` and `commSnr_alignedPrecoder` (`Papers/arxiv_2205_04010/SignalModel.lean`).

## Source & Attribution

- **Title**: *The Degrees-of-Freedom in Monostatic ISAC Channels: NLoS Exploitation vs. Reduction*
- **Authors / Creators**: Shihang Lu, Fan Liu, Lajos Hanzo
- **Source Preprint & Publication**: `arXiv:2205.04010v1` (<https://arxiv.org/abs/2205.04010>), published in *IEEE Transactions on Vehicular Technology*, DOI: <https://doi.org/10.1109/TVT.2022.3210307>
- **Copyright Notice**: Copyright © 2022 Shihang Lu, Fan Liu, Lajos Hanzo
- **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Warranty Disclaimer**: Pursuant to Section 5 of the CC BY 4.0 license, the original work and this adapted formalization are provided "as-is" without warranties or representations of any kind, express or implied.
- **Adaptation / Modification Notice**: This repository directory (`Papers/arxiv_2205_04010/`) contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the original preprint (`arxiv_paper.tex`), translating definitions, theorem statements, and proofs into formal Lean 4 code with documented adjustments and counterexamples in `## Formalization Notes`.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or publisher is implied.
