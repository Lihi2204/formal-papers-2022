# Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable Sample Efficiency (`arXiv:2204.09787v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Qi Cai, Zhuoran Yang, and Zhaoran Wang, *Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable Sample Efficiency* (`arXiv:2204.09787v2`).

All compiled definitions, assumptions, algorithm specifications, lemmas, corollaries, and the main sample-efficiency theorem are formalized inside `namespace Papers.arxiv_2204_09787`, supported by reusable reproducing-kernel Hilbert space mean-embedding and projection theory in `PaperLib.Analysis.ReproducingKernel.MeanEmbedding` and Ville's maximal inequality in `PaperLib.Statistics.Sequential.Ville`.

## Source & Attribution

- **Title**: *Reinforcement Learning from Partial Observation: Linear Function Approximation with Provable Sample Efficiency*
- **Author(s)**: Qi Cai, Zhuoran Yang, Zhaoran Wang
- **Copyright**: Copyright © 2022 Qi Cai, Zhuoran Yang, Zhaoran Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.09787 (`arXiv:2204.09787v2`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

### Paper Modules (`Papers/arxiv_2204_09787/`)

| Module | Contents |
| :--- | :--- |
| `Model.lean` | Episodic POMDP carrier (`EpisodicPOMDP`), histories (`FullHist`, `PreActionHist`), deterministic & mixing policies (`DetPolicy`, `MixingPolicy`), interventional trajectory laws, state/observation density families |
| `Bridge.lean` | Emission and bridge integral operators, Assumptions 2.1–2.2 (`HasLinearApprox`, `HasInvertibleEmission`), Bridge Property (`Lemma F.1`) |
| `Operators.lean` | Two-step densities, bridge kernel $\mathcal{B}^\theta_{h,a}$, operators $\mathbb{F}^\theta_{h,a}$ and $\mathbb{V}^\theta_{h,a}$, $L^\infty$ and $L^1$ bounds, adjoint identity |
| `Trajectory.lean` | Trajectory marginalization and one-step disintegration identities |
| `Bellman.lean` | Full-memory and finite-memory Bellman operators, backward value functions $V^{\theta,\pi}_h$, `Lemma 3.1`, `Corollary 3.2`, `Lemma 4.2` |
| `ValueBound.lean` | State Q-function representation (`Lemma F.3`), uniform value bound $|V^{\theta,\pi}_h| \le \gamma H$ (`Lemma F.4`), state-conditioned Bellman equivalence (`Lemma F.2`) |
| `EstEq.lean` | General and specialized estimating equations (`Lemma C.1`, `Lemma 3.3`), transpose estimating equation (`Lemma E.3`) |
| `Projection.lean` | RKHS Assumption 3.4 (`HasRKHSKernel`), Gram matrix $G$, projection operator $\mathbb{S}$ and projected density $\hat{\rho}$, `Lemma E.1`, $L^1$ projection stability |
| `LinearKernel.lean` | Linear kernel POMDPs (`Definition A.1`), tabular universality (`Lemma A.2`) |
| `LinearKernelAsmp1.lean` | Verification of Assumption 2.1 for linear kernel POMDPs (`Lemma A.3`) |
| `LinearBridge.lean` | Bridge RKHS Assumption A.4 (`HasBridgeRKHSKernel`), verification of Assumption 2.2 (`Lemma A.5`), concrete non-uniform witness |
| `Telescope.lean` | Error telescoping bound (`Lemma 4.4`) for deterministic and mixing policies |
| `HilbertPinelis.lean` | Self-contained proofs of Pinelis's infinite- and finite-horizon maximal inequalities in complete real inner product spaces (`martingale_measureReal_exists_norm_ge_le`, `martingale_measureReal_exists_le_norm_ge_le`) via `PaperLib.Statistics.Sequential.Ville` |
| `Concentration.lean` | Online `OP-TENET` run (`Algorithm1Run`, `Algorithm 1`), RKHS martingale concentration via `HilbertPinelis.lean`, high-probability event $\mathcal{G}$ (`Lemma E.2`) |
| `ConcreteRun.lean` | Concrete non-uniform two-state, two-observation, two-action, horizon-two stochastic witness of `Algorithm1Run` |
| `PinelisCounterexample.lean` | Explicit counterexample demonstrating that the pathwise quadratic-variation hypothesis in `Lemma F.7` (`appendix.tex:1878-1887`) is insufficient |
| `PrefixHistoryDisintegration.lean` | Joint `(state, pre-action history)` density and trajectory disintegration |
| `StateError.lean` | State-dependent Bellman error $e_h(s_{h-1})$, uniform upper bound (`Lemma F.6`), trajectory tower inequality (`(D.2)`) |
| `RegretTransformMix.lean` | Mixing-policy state-observation marginals and bridge identity for regret transformation |
| `RegretTransformEmission.lean` | Mixing-policy emission and three-step observation marginal identity |
| `RegretTransformPairBound.lean` | Single-action-pair $L^1$ regret transformation bound |
| `RegretTransform.lean` | Regret transformation inequality (`Lemma F.5`) |
| `MainTheorem.lean` | Confidence threshold (`(4.1)`), Statistical Guarantee (`Lemma 4.3`), Main Sample-Efficiency Theorem (`Theorem 4.1`), unconditional non-degenerate joint witness |

### Shared Library Modules (`PaperLib/`)

| Module | Contents |
| :--- | :--- |
| `PaperLib.Analysis.ReproducingKernel.MeanEmbedding` | Kernel mean embeddings of measures and densities into an RKHS, embedded Gram matrices, closed-form orthogonal projection in RKHS norm, Gaussian-kernel separability and positive definiteness witnesses |
| `PaperLib.Statistics.Sequential.Ville` | Ville's maximal supermartingale inequality and conditional Radon–Nikodym martingale foundations |

## Statement Correspondence

| Source Item | Location | Lean Declaration (`Papers.arxiv_2204_09787`) |
| :--- | :--- | :--- |
| Assumption 2.1 | `body.tex:110-115` | `EpisodicPOMDP.HasLinearApprox` |
| Assumption 2.2 | `body.tex:127-138` | `EpisodicPOMDP.HasInvertibleEmission` |
| Lemma 3.1 | `body.tex:232-240` | `EpisodicPOMDP.lemma_blemma_cond`, `EpisodicPOMDP.lemma_blemma_traj` |
| Corollary 3.2 | `body.tex:282-291` | `EpisodicPOMDP.lemma_coro1_traj`, `EpisodicPOMDP.lemma_coro1_cond` |
| Lemma 3.3 | `body.tex:309-326` | `EpisodicPOMDP.lemma_esteq` |
| Assumption 3.4 | `body.tex:358-360` | `EpisodicPOMDP.HasRKHSKernel` |
| Algorithm 1 | `body.tex:510-529` | `EpisodicPOMDP.Algorithm1Run` |
| Theorem 4.1 | `body.tex:539-550` | `EpisodicPOMDP.theorem_main` |
| Lemma 4.2 | `body.tex:566-575` | `EpisodicPOMDP.lemma_dec` |
| Lemma 4.3 | `body.tex:590-600` | `EpisodicPOMDP.lemma_acc` |
| Lemma 4.4 | `body.tex:604-615` | `EpisodicPOMDP.lemma_tel`, `EpisodicPOMDP.lemma_tel_mix` |
| Definition A.1 | `appendix.tex:9-25` | `LinearKernelPOMDP` |
| Lemma A.2 | `appendix.tex:29-46` | `tabularLinearKernelPOMDP_universal` |
| Lemma A.3 | `appendix.tex:51-152` | `LinearKernelPOMDP.asmp1_ver` |
| Assumption A.4 | `appendix.tex:167-169` | `LinearKernelPOMDP.HasBridgeRKHSKernel` |
| Lemma A.5 | `appendix.tex:179-282` | `LinearKernelPOMDP.hasInvertibleEmission`, `LinearKernelPOMDP.hasInvertibleEmissionOfFinite`, `LinearKernelPOMDP.hasInvertibleEmissionOfEmitIndep`, `LinearKernelPOMDP.linearKernelZ_left_inv_on_span`, `LinearKernelPOMDP.linearKernelZ_l1_le`, counterexample `exists_linearKernelPOMDP_hasBridgeRKHSKernel_not_hasInvertibleEmission` |
| Lemma C.1 | `appendix.tex:665-786` | `EpisodicPOMDP.lemma_esteq_g` |
| Lemma E.1 | `appendix.tex:912-927` | `EpisodicPOMDP.lemma_proj_conjugate` |
| Lemma E.2 | `appendix.tex:938-949` | `EpisodicPOMDP.lemma_event` |
| Lemma E.3 | `appendix.tex:958-968` | `EpisodicPOMDP.lemma_vop` |
| Lemma F.1 | `appendix.tex:1448-1505` | `EpisodicPOMDP.bridge_property`, `EpisodicPOMDP.bridge_property_zero`, `EpisodicPOMDP.bridge_property_ae` |
| Lemma F.2 | `appendix.tex:1508-1561` | `EpisodicPOMDP.lemma_blemma_g` |
| Lemma F.3 | `appendix.tex:1565-1670` | `EpisodicPOMDP.lemma_911118` |
| Lemma F.4 | `appendix.tex:1672-1693` | `EpisodicPOMDP.lemma_coro2` |
| Lemma F.5 | `appendix.tex:1696-1833` | `EpisodicPOMDP.lemma_regret_transform` |
| Lemma F.6 | `appendix.tex:1835-1873` | `EpisodicPOMDP.lemma_eupperbound` |
| Lemma F.7 | `appendix.tex:1878-1896` | Counterexample: `pinelis_pathwise_counterexample`; sharp repairs: `martingale_measureReal_exists_norm_ge_le`, `martingale_measureReal_exists_le_norm_ge_le` |
| Non-vacuity witnesses | — | `exists_nonvacuous_mainthm`, `exists_concrete_algorithm1Run`, `exists_linearKernelPOMDP_asmp1_asmp4` |

## Formalization Notes

### Pathwise Quadratic Variation in Pinelis's Inequality (`Lemma F.7`, `appendix.tex:1878-1887`, `arXiv:2204.09787v2`)

In `appendix.tex:1878-1887` (`arXiv:2204.09787v2`), `Lemma F.7` states that for any Hilbert-space martingale $\{\mathcal{M}_j\}_{j \ge 1}$ and $c > 0$ satisfying the pathwise bound
$$\sum_{j=1}^{\infty} \|\mathcal{M}_{j+1} - \mathcal{M}_j\|_{\mathcal{H}}^2 \le c^2,$$
one has for every $\varepsilon > 0$ that
$$\mathbb{P}\Bigl(\sup_{j \ge 1} \|\mathcal{M}_j\|_{\mathcal{H}} \ge \varepsilon\Bigr) \le 2\exp\Bigl(-\frac{\varepsilon^2}{2c^2}\Bigr).$$

As stated, this inequality requires two strengthenings to match Pinelis (1994, Theorem 3.5; 1992, Theorem 3):

1. **Initial-zero condition ($\mathcal{M}_1 = 0$):** Without $\mathcal{M}_1 = 0$, a constant martingale $\mathcal{M}_j \equiv v$ with $\|v\|_{\mathcal{H}} = \varepsilon > 0$ has zero increments while exceeding $\varepsilon$ with probability $1$.
2. **Deterministic step-wise $L^\infty$ increment bounds rather than pathwise quadratic variation:** Even with $\mathcal{M}_0 = 0$, bounding the realized pathwise sum $\sum_j \|\mathcal{M}_{j+1}(\omega) - \mathcal{M}_j(\omega)\|_{\mathcal{H}}^2 \le c^2$ does not imply the tail bound $2\exp(-\varepsilon^2 / (2c^2))$. An asymmetric mean-zero stopped random walk on $\mathbb{R}$ starting at $M_0 = 0$ that steps by $+1/7$ with probability $5/6$ and by $-5/7$ with probability $1/6$ (stopping upon the first negative jump or at step $25$) has pathwise sum of squared increments at most $1$ along every trajectory, yet satisfies
   $$\mathbb{P}\Bigl(\exists j,\, \tfrac{25}{7} \le |M_j|\Bigr) = \Bigl(\frac{5}{6}\Bigr)^{25} > 2\exp\Bigl(-\frac{(25/7)^2}{2}\Bigr).$$

**Formalized counterexample and sharp repair:**

* **Counterexample:** `Papers.arxiv_2204_09787.pinelis_pathwise_counterexample` (`Papers/arxiv_2204_09787/PinelisCounterexample.lean`) constructs this explicit 25-step real-valued martingale on `Fin 26` starting at $M_0 = 0$ with pathwise $\sum_k \|M_{k+1}(\omega) - M_k(\omega)\|^2 \le 1$ and proves $(5/6)^{25} > 2\exp(-(25/7)^2 / 2)$ under standard Lean axioms.
* **Sharp repair:** `Papers.arxiv_2204_09787.martingale_measureReal_exists_norm_ge_le` (infinite horizon, `∀ n, ∑ k ∈ Finset.range n, b k ^ 2 ≤ b_star ^ 2`) and `Papers.arxiv_2204_09787.martingale_measureReal_exists_le_norm_ge_le` (finite horizon $N$, `Papers/arxiv_2204_09787/HilbertPinelis.lean`) prove Pinelis's maximal exponential inequality in arbitrary complete real inner product spaces assuming $M_0 = 0$ a.e. and deterministic step-wise bounds $\|M_{j+1} - M_j\|_{\mathcal{H}} \le b_j$ a.e., yielding $\mathbb{P}(\exists j,\, r \le \|M_j\|_{\mathcal{H}}) \le 2\exp(-r^2 / (2 b_*^2))$.
* **Downstream recovery:** In the paper's proof of `Lemma E.2` (`appendix.tex:1343-1375`), the RKHS martingale increments satisfy the deterministic uniform bound $\|\mathcal{M}_{j+1} - \mathcal{M}_j\|_{\mathcal{H}} \le 2 / k$ (`Papers.arxiv_2204_09787.EpisodicPOMDP.norm_rkhsMartingale_step_le`) because $|\mathcal{K}| \le 1$, with $\sum_{j=0}^{k-1} (2 / k)^2 = 4 / k$. Indexing from $\mathcal{M}_0 = 0$ (`Papers.arxiv_2204_09787.EpisodicPOMDP.rkhsMartingale`) and applying the repaired Pinelis inequality recovers `Lemma E.2`, `Lemma 4.3`, and `Theorem 4.1` completely intact under standard Lean axioms.

### $\mu_{\mathcal{S}}$-Almost-Everywhere Backward Linear Approximation and Kernel Formulation of Invertible Emissions (`Assumptions 2.1–2.2` & `Lemma A.3`, `body.tex:110-138`, `appendix.tex:51-152, 781, 1482, 1690`, `arXiv:2204.09787v2`)

* **$\mu_{\mathcal{S}}$-a.e. backward inclusion (`Assumption 2.1`):** In `body.tex:101, 110-115, 119`, probability density functions on $\mathcal{S}$ represent elements of $\Delta(\mathcal{S}) \subset L^1(\mathcal{S})$, which are defined up to $\mu_{\mathcal{S}}$-null sets. On continuous state spaces such as $(\mathbb{R}, \mathrm{Leb})$, products $[u(s)]_i [v(s)]_j$ in `LinearKernelPOMDP` (`Definition A.1`, `appendix.tex:9-25`) can vanish $\mu_{\mathcal{S}}$-almost everywhere without vanishing pointwise everywhere (e.g., if $[v]_j$ has a positive spike on a $\mu_{\mathcal{S}}$-null set), preventing normalization of zero-integral pairs and making pointwise containment in `convexHull ℝ (Set.range ψ)` fail for a finite basis $\{\psi_k\}_{k=1}^{d_{\rm s}} \subset \Delta(\mathcal{S})$ across varying parameters. Accordingly, `EpisodicPOMDP.HasLinearApprox.backward_mem_hull` (`Papers/arxiv_2204_09787/Bridge.lean`) formalizes $\mathcal{F}'_{\rm s} \subset \mathrm{conh}(\psi)$ as $\mu_{\mathcal{S}}$-almost-everywhere agreement (`∀ f ∈ M.backwardStateDensitySet, ∃ g ∈ convexHull ℝ (Set.range ψ), f =ᵐ[M.μS] g`). Under this canonical $L^1(\mu_{\mathcal{S}})$ formulation, `LinearKernelPOMDP.backward_ae_mem_hull`, `LinearKernelPOMDP.backward_mem_hull_stateBasis`, `LinearKernelPOMDP.hasLinearApprox`, and `LinearKernelPOMDP.asmp1_ver` (`Papers/arxiv_2204_09787/LinearKernelAsmp1.lean`) hold unconditionally for arbitrary measurable state spaces without null-set vanishing hypotheses, and the statement of `EpisodicPOMDP.lemma_regret_transform` (`Papers/arxiv_2204_09787/RegretTransform.lean`) holds unchanged.
* **Kernel-level bridge conditions (`Assumption 2.2`):** In `body.tex:127-138`, Assumption 2.2 introduces the integral kernel $\mathcal{Z}^\theta_h : \mathcal{S} \times \mathcal{O} \to \mathbb{R}$ and writes $\mathbb{Z}^\theta_h \mathbb{O}^\theta_h f = f$ on $\mathrm{span}(\psi)$ and $\|\mathbb{Z}^\theta_h\|_{1 \to 1} \le \gamma$, while the paper's proofs apply these pointwise as $\int_{\mathcal{S}} |\mathcal{Z}^\theta_h(s, o)|\,d\mu_{\mathcal{S}}(s) = \|\mathbb{Z}^\theta_h \delta_o\|_1 \le \gamma$ (`appendix.tex:781, 1690`) and $(\mathbb{Z}^\theta_h \mathbb{O}^\theta_h f)(s) = f(s)$ (`appendix.tex:1482-1484, 1531-1533`). `EpisodicPOMDP.HasInvertibleEmission` (`Papers/arxiv_2204_09787/Bridge.lean`) records these exact kernel conditions (`l1_Z_le` and `left_inv_on_span`), which imply the $L^1$ operator bounds `bridgeOp_norm_le` and `bridgeOp_comp_emissionOp` and are verified directly in `LinearBridge.lean` and `ConcreteRun.lean`.

### Parameter-Uniform Bridge Bound in Linear Kernel POMDPs (`Assumption A.4` & `Lemma A.5`, `appendix.tex:156-282`, `arXiv:2204.09787v2`)

In `appendix.tex:156-192` (`arXiv:2204.09787v2`), the paper writes $\nu_{h, i}(o) = \int_{\mathcal{S}} \mathcal{E}^\theta_h(o \mid s)\,\psi_i(s)\,d\mu_{\mathcal{S}}(s)$ and $\Lambda_h$ while suppressing the parameter index $\theta \in \Theta$, and defines $\gamma = d_{\rm s} \max_{h \in [H]} \|(\Lambda_h)^{-1}\|_{1 \to 1}$ (printed with $d$ for $d_{\rm s}$ at `appendix.tex:187`) even though Assumption 2.2 (`body.tex:127-138`) requires a $\theta$-uniform operator norm bound $\|\mathbb{Z}^\theta_h\|_{1 \to 1} \le \gamma$. For infinite $\Theta$ with $\theta$-varying emissions, `Assumption A.4` ($\Lambda^\theta_h \succ 0$ for every $\theta, h$) does not by itself yield a $\theta$-uniform bound or `HasInvertibleEmission`: `Papers.arxiv_2204_09787.exists_linearKernelPOMDP_hasBridgeRKHSKernel_not_hasInvertibleEmission` (`Papers/arxiv_2204_09787/LinearBridge.lean`) constructs an explicit horizon-$3$ linear kernel POMDP with $\Theta = \mathbb{N}$ satisfying both `HasLinearApprox` and `HasBridgeRKHSKernel` whose inverse-Gram column $L^1$ norms are unbounded and for which `IsEmpty (LK.M.HasInvertibleEmission A1)` holds under standard Lean axioms. In `Papers/arxiv_2204_09787/LinearBridge.lean`, `LinearKernelPOMDP.nu`, `LinearKernelPOMDP.Lambda`, and `LinearKernelPOMDP.gammaBound` track $\theta$ explicitly (`ds * sSup (LK.invLambdaNormSet A1 A4)` over $(\theta, h, j) \in \Theta \times [H] \times [d_{\rm s}]$). `LinearKernelPOMDP.hasInvertibleEmission` therefore requires the uniform boundedness hypothesis `hbdd : BddAbove (LK.invLambdaNormSet A1 A4)` when $\Theta$ is infinite and $\mathcal{E}^\theta_h$ depends on $\theta$, while `LinearKernelPOMDP.hasInvertibleEmissionOfFinite` (under `[Finite Θ]`) and `LinearKernelPOMDP.hasInvertibleEmissionOfEmitIndep` (when $\mathcal{E}^\theta_h$ is $\theta$-independent) discharge `hbdd` automatically.

### Pointwise Conditioning Regularity and Trajectory-Level Formulations (`Lemma F.1`, `Lemma 3.1`, `Corollary 3.2`, `body.tex:232-291`, `appendix.tex:1448-1505`, `arXiv:2204.09787v2`)

The pointwise-conditioned identities `EpisodicPOMDP.bridge_property` (`Papers/arxiv_2204_09787/Bridge.lean`), `EpisodicPOMDP.lemma_blemma_cond`, and `EpisodicPOMDP.lemma_coro1_cond` (`Papers/arxiv_2204_09787/Bellman.lean`) quantify over arbitrary individual pre-observation histories $\sigma_{h-1} \in \mathrm{PreActionHist}\;O\;A\;m$ rather than $\mathbb{P}_{\theta, \pi}$-almost-every history:

* `hpos : M.sigmaMarginalDensity θ m σ ≠ 0` (in `lemma_blemma_cond` and `lemma_coro1_cond`) excludes zero-probability histories $p_\theta(\sigma_m) = 0$ (where conditional densities are totalized to `M.initDensity` in `Model.lean`).
* `hint` (in `bridge_property`, `lemma_blemma_cond`, and `lemma_coro1_cond`) supplies pointwise $\mu_{\mathcal{S}}$-integrability of the prefix-transition product needed for `condStateGivenSigma_mem_span` at an arbitrary individual $\sigma$ (on general continuous spaces, `prefixJointDensity` is guaranteed $\mu_{\mathcal{S}}$-integrable almost everywhere rather than on every null-set observation).

All corresponding unconditional counterparts—`EpisodicPOMDP.lemma_blemma_traj`, `EpisodicPOMDP.lemma_coro1_traj`, `EpisodicPOMDP.lemma_blemma_cond_zero`, `EpisodicPOMDP.bridge_property_zero`, `EpisodicPOMDP.bridge_property_ae` (`Papers/arxiv_2204_09787/Trajectory.lean`), and `LinearKernelPOMDP.bridge_property` (`Papers/arxiv_2204_09787/LinearKernel.lean`)—hold without `hpos` or `hint`.

### Horizon Range and Step-Index Normalizations (`body.tex:96-107`, `appendix.tex:119, 1031, 1699, 1779`, `arXiv:2204.09787v2`)

* **`forwardStateDensitySet` (`body.tex:96-97`):** `EpisodicPOMDP.forwardStateDensitySet` (`Papers/arxiv_2204_09787/Model.lean`) ranges over `1 ≤ h ∧ h ≤ M.H` (matching $[H]$) together with `M.initDensity` (the $h = 1$ case noted at `body.tex:101`).
* **`obsTripleDensitySet` (`body.tex:103-106`, `appendix.tex:119`):** `body.tex:103-106` indexes $\mathcal{F}_{\rm o}$ over $(\mathbf{o}_{h:h+2} \mid \mathbf{a}_h = a, \mathbf{a}_{h+1} = a')$ for $h \in [H]$ (and `appendix.tex:119` writes $[H-1]$), whereas the estimating equations and algorithm (`body.tex:309, 517`, `appendix.tex:665, 958, 1696`) shift this index to $(\mathbf{o}_{h-1}, \mathbf{o}_h, \mathbf{o}_{h+1})$ conditioned on $(\mathbf{a}_{h-1} = a, \mathbf{a}_h = a')$ over $h \in \{2, \dots, H\}$ (terminating at $o_{H+1}$ after $a_H$). `EpisodicPOMDP.obsTripleDensitySet` uses this consistent `2 ≤ h ∧ h ≤ M.H` range throughout.
* **`Lemma F.5` (`appendix.tex:1699, 1779`, `arXiv:2204.09787v2`):** The displayed bound in `appendix.tex:1699` (and `appendix.tex:1031, 1061`) prints $\mathbb{E}_{\theta^*, \overline{\pi}_k}[e^k_h(\mathbf{s}_h)]$ (and `appendix.tex:1779` prints $e^k_H(\mathbf{s}_{h-1})$), while $e^k_h$ is defined on $s_{h-1}$ (`body.tex:582`, `(4.5)`), `Lemma 4.3` (`body.tex:594`) and `Theorem 4.1` (`appendix.tex:849, 858`) apply $\mathbb{E}_{\theta^*, \overline{\pi}_k}[e^k_h(\mathbf{s}_{h-1})]$, and the proof (`appendix.tex:1772-1824`) integrates against the marginal of $\mathbf{s}_{h-1}$. `EpisodicPOMDP.lemma_regret_transform` (`Papers/arxiv_2204_09787/RegretTransform.lean`) formalizes the intended $\mathbf{s}_{h-1}$ marginal (`M.stateMarginalDet M.thetaStar π' (h - 1) s * M.stateError A2 θ M.thetaStar π h s`).
