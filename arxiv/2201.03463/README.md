# Universality of Cutoff for Exclusion with Reservoirs (`arXiv:2201.03463`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Justin Salez's paper establishing universal mixing-time bounds,
Peres' product characterization of cutoff, Perron delocalization criteria, five-metric cutoff
equivalences, and high-dimensional box asymptotics for the symmetric exclusion process in contact
with external particle reservoirs.

## Formalization Notes

All notes below refer to the compiled LaTeX source `draft.tex` of
Justin Salez, *Universality of cutoff for exclusion with reservoirs* (`arXiv:2201.03463v2`,
DOI: `https://doi.org/10.1214/22-aop1600`), verified against standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

### 1. Semi-open box Perron eigenvector orientation (Section 1.3, Corollary 9, `draft.tex:360`)

- **Source text (`lines 171–175, 207, 352, 358–361`, `co:ex`)**:
  Section 1.1 (`lines 171–175, 207`) and Section 1.3 (`line 352`) define the semi-open box of
  dimensions $n_1 \times \cdots \times n_d$ as the subset $V = [n_1] \times \cdots \times [n_d]$
  induced inside the positive-integer semi-lattice $\mathcal{G} = \mathbb{N}^d$ where
  $\mathbb{N} = \{1, 2, \ldots\}$. Under the induced-network construction (`lines 171–175`), along
  each coordinate $k$ the lower face $i_k = 1$ has no neighbors in $\mathbb{N} \setminus [n_k]$
  (reflecting boundary $\kappa = 0$), whereas the upper face $i_k = n_k$ is adjacent to
  $n_k + 1 \notin [n_k]$ (open reservoir rate $\kappa = 1$). Corollary 9 (`line 360`) writes
  $$\psi(i_1, \ldots, i_d) = \prod_{k=1}^d \sqrt{\frac{4}{2 n_k + 1}} \sin\!\left(\frac{\pi i_k}{2 n_k + 1}\right).$$
- **Analysis**:
  The sine profile $\sin(\pi i_k / (2 n_k + 1))$ vanishes at the virtual node $i_k = 0$ rather than
  $i_k = n_k + 1$, so it corresponds to placing the reservoir at $i_k = 1$ and reflecting at
  $i_k = n_k$. On the network induced in $\{1, 2, \ldots\}$ (reservoir at $i_k = n_k$, modeled on
  `0`-indexed `Fin m` by `semiOpenSegment1D m` via `semiOpenSegment1D_eq_comapEquiv_induced`), the
  unreversed vector fails the Perron eigenvalue equation already for $d = 1, n_1 = 2$
  (`neg_laplaceMatrix_semiOpenSegment1D_two_mulVec_unreversed_ne` in `SegmentSpectrum.lean`).
- **Formalized resolution**:
  - `perronVec_semiOpenSegment1D` (`SegmentSpectrum.lean`) and `perronVec_semiOpenBoxNetwork`
    (`BoxSpectrum.lean`) establish the exact Perron eigenvector for the `{1, 2, ...}^d`-induced
    semi-open box using the reversed coordinate $n_k + 1 - i_k$ (`dims k - (x k).1` on `0`-indexed
    `Fin (dims k)`).
  - `perronVec_lowerSemiOpenSegment1D` and `perronVec_lowerSemiOpenBoxNetwork` formalize the
    reflected convention with reservoirs at $i_k = 1$, where the unreversed formula on `line 360`
    holds verbatim.
  - Because coordinate reversal (`Fin.revPerm`) preserves both $\lambda$ and $\langle \psi, \mathbf{1}\rangle^2$,
    every mixing-time inequality, `O(n^2)` hypercube estimate, and cutoff statement in Corollary 9
    is completely unaffected.

### 2. Implicit diverging network size $|V_n| \to \infty$ in Corollary 7 (`draft.tex:322–332`)

- **Source text (`lines 322–332`, `co:smooth`)**:
  Corollary 7 states that for any sequence of networks $(G_n)_{n \ge 1}$ satisfying
  $\langle \psi_n, \mathbf{1}\rangle^2 \ge |V_n|^{1 - o(1)}$, cutoff occurs at time
  $t_n = \frac{\log |V_n|}{2 \lambda_n}$, i.e. $\frac{t_{\mathrm{mix}}^{(n)}(\varepsilon)}{t_n} \to 1$
  for every $\varepsilon \in (0, 1)$.
- **Analysis**:
  Unlike Corollary 4 (`co:cutoff`, where both cutoff and $\lambda_n t_{\mathrm{mix}}^{(n)}(1/4) \to \infty$
  automatically force $|V_n| \to \infty$ via Corollary 5) and Corollary 9 (`co:ex`, where
  $(\log |V_n|) / d_n \to \infty$ with $d_n \ge 1$ automatically forces $|V_n| \to \infty$, proved in
  `tendsto_card_atTop_of_tendsto_log_div_dim`), the hypothesis
  $\langle \psi_n, \mathbf{1}\rangle^2 \ge |V_n|^{1 - o(1)}$ alone permits bounded network sizes.
  For instance, on the constant 2-vertex open segment $G_n = \mathrm{openSegment1D}\ 2$ ($|V_n| = 2$),
  one has exact maximal balance $\langle \psi_n, \mathbf{1}\rangle^2 = 2 = |V_n|^{1 - 0}$
  (`perronVec_openSegment1D_two_dotProduct_one_sq` and
  `isPerronDelocalized_const_openSegment1D_two`), yet total-variation cutoff fails for every
  $\rho \in (0, 1)$ (`not_exclCutoff_const_openSegment1D_two` in `Cutoff.lean`).
- **Formalized resolution**:
  `tendsto_exclMixTime_div_of_isPerronDelocalized`,
  `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized`, and the Corollary 8 stronger-metric
  cutoff theorems in `Cutoff.lean` make the standard asymptotic hypothesis
  `Tendsto (fun n ↦ Fintype.card (V n)) atTop atTop` (`|V_n| → ∞`) explicit.

### 3. Minor Typographical Note (Section 1.2, Corollary 6, `draft.tex:318`)

- In the displayed inequality of Corollary 6 (`co:LB`, `line 318`), the denominator is
  printed as $2\gamma$ rather than $2\lambda$ (by Corollary 2, $\gamma = \lambda$ for $\rho \in (0, 1)$,
  and the proof on `line 735` writes $2\lambda$ directly). `le_exclMixTime` (`MainResults.lean`)
  uses `2 * G.spectralParam` (`2\lambda`), which is valid even at the boundary densities $\rho \in [0, 1]$.

## Source & Attribution

- **Title**: *Universality of cutoff for exclusion with reservoirs*
- **Author(s)**: Justin Salez
- **Copyright**: Copyright © 2022 Justin Salez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.03463 (`arXiv:2201.03463v2`); published in *Annals of Probability* (2023), DOI: https://doi.org/10.1214/22-aop1600
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, remark, lemma, theorem, and corollary of `arXiv:2201.03463v2` (Sections 1–3,
including all stronger-metric extensions and high-dimensional box examples) is formalized and
machine-checked using only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
without incomplete proofs or custom axioms. Two minor statement adjustments uncovered during kernel
verification (semi-open Perron eigenvector coordinate orientation in Corollary 9 and the implicit
diverging vertex count `|V_n| → ∞` in Corollary 7, accompanied by machine-checked 2-vertex
counterexamples) are documented in `## Formalization Notes`.

General domain infrastructure developed alongside this formalization lives in `PaperLib`:
- `PaperLib.Probability.MarkovProcess.FiniteDiscrepancy`: finite-state probability discrepancy
  metrics (`tvDistVec`, `sepDistVec`, `klDivVec`, `l2DivVec`, `linfDivVec`), Pinsker,
  Bretagnolle–Huber, Aldous–Diaconis strong stationary times, and Wasserstein-1 perturbation bounds.
- `PaperLib.Probability.MarkovProcess.ReversibleSpectralGap`: reversible continuous-time Markov
  chain generators, Dirichlet forms, Rayleigh variational spectral gaps, `L^2(π)` exponential decay,
  and Chapman–Kolmogorov heat-kernel doubling (`exp_two_mul_smul_diag_div_sub_one`).
- `PaperLib.Probability.MixingCutoff.Continuous`: continuous-time discrepancy mixing times
  (`contProfileMixingTime`) and bounded/unbounded cutoff (`HasContinuousCutoff`,
  `HasUnboundedContinuousCutoff`, Peres product necessity, window sufficiency, and divergence-transfer
  lemmas).

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv-2201.03463.lean` | Top-level umbrella module re-exporting all 13 paper modules |
| `Papers/arxiv-2201.03463/NetworkSpectrum.lean` | Conductance networks `ReservoirNetwork`, graph-induced networks, Laplace matrix `Δ`, positive definiteness of `-Δ`, Perron pair `(λ, ψ)`, survival ODE (`death`), and Parseval identity (`zz:key`) |
| `Papers/arxiv-2201.03463/SegmentSpectrum.lean` | Network equivalence pullback, binary Cartesian product `ReservoirNetwork.prod`, Kronecker-sum tensorization, 1D open/semi-open segments, induced `ℤ`/`ℕ+` line bridges, exact 1D `(λ, ψ)`, and `(4 / π²) m ≤ ⟨ψ, 1⟩²` |
| `Papers/arxiv-2201.03463/Perturbation.lean` | Product Bernoulli law `bernoulliProdDist`, random site perturbations `perturbedDist` (`def:pert`), negative dependence `IsNegDep` (`assume:NA`), negative correlation `IsNegCorr` (`assume:NC`), and pointwise limit closure |
| `Papers/arxiv-2201.03463/PerturbationBounds.lean` | Wasserstein-1 bound (`bound:W1`), Lemma 10 (`lm:L2`), Remark 1 sharpness on independent site indicators, and Lemma 11 (`lm:L1`, Paley–Zygmund lower bound) |
| `Papers/arxiv-2201.03463/ExclusionProcess.lean` | Exclusion generator `exclGenerator`, Bernoulli reversibility, Markov semigroup `exclSemigroup`, transitions `exclTransition`, mixing times (`exclMixTime`, `exclSepMixTime`, `exclKlMixTime`, `exclL2MixTime`, `exclLinfMixTime`), and deterministic graphical folding |
| `Papers/arxiv-2201.03463/GraphicalConstruction.lean` | Infinite-horizon Poisson clock probability space `(GraphSpace, graphMeasure)` on edge swaps and reservoir refreshes, pathwise processes `(X_t, X_t^⋆, Y_t, Z_t)`, and Kolmogorov generator verification |
| `Papers/arxiv-2201.03463/GraphicalCoupling.lean` | Lemma 12 (`perturbation`): conditional equilibrium independence of `X_t^⋆` given `(Y_t, Z_t)`, random perturbation representation `exclTransition_eq_perturbedDist`, and duality `zMarginal_noiseLaw_eq_exclTransition_zero` |
| `Papers/arxiv-2201.03463/StrongStationaryTime.lean` | Remark 2 (`rk:sst`): graphical absorption time `τ = inf {t ≥ 0 : Z_t = 0}` as an Aldous–Diaconis strong stationary time, sharp for constant reservoir density `ρ` from `extremalState` |
| `Papers/arxiv-2201.03463/NegativeDependence.lean` | Lemma 13 (`lm:ND`): BBL negative dependence preservation under edge swaps, site refreshes, and continuous-time `exclSemigroup` via Lie–Trotter product approximation; Lemma 14 (`reuse`): closed mean ODE `d/dt p(t) = Δ p(t)` |
| `Papers/arxiv-2201.03463/MainResults.lean` | Theorem 1 (`th:main`), ergodic convergence, Corollary 2 (`co:gap`), Corollary 3 (`co:width`), Corollary 5 (`co:UB`), Corollary 6 (`co:LB`), and Corollary 8 fixed-time bounds (`co:metrics`) |
| `Papers/arxiv-2201.03463/Cutoff.lean` | Corollary 4 (`co:cutoff`), Corollary 7 (`co:smooth` + 2-vertex bounded-size counterexample), and Corollary 8 sequence-level cutoff in `d_KL`, `L^2(π)`, `d_sep`, and `L^∞` |
| `Papers/arxiv-2201.03463/BoxSpectrum.lean` | Indexed product networks `productBoxNetwork`, Kronecker-sum tensorization (`tensor`), `ℤ^d` / `ℕ+^d` lattice bridges, exact `(λ, ψ)` on open/semi-open/hybrid boxes, and `(4 / π²)^d |V| ≤ ⟨ψ, 1⟩²` |
| `Papers/arxiv-2201.03463/BoxCutoff.lean` | Corollary 9 (`co:ex`): dimension-uniform two-sided box mixing bounds, five-metric cutoff under `log |V_n| / d_n → +∞`, and uniform `O(n²)` estimates for open `[n]^d`, semi-open `[n]^d`, and the 3-side `n × n` grid |

## Paper-to-Lean Correspondence

| Paper Item (`draft.tex`) | Lean Declaration(s) | Module |
|:--- |:--- |:--- |
| §1.1 Induced network & Laplace matrix `Δ` (`lines 170–183`) | `ReservoirNetwork`, `inducedReservoirNetwork`, `ReservoirNetwork.laplaceMatrix`, `ReservoirNetwork.posDef_neg_laplaceMatrix` | `NetworkSpectrum.lean` |
| §1.1 Exclusion generator, equilibrium `π`, mixing time (`def:mixing`) | `exclGenerator`, `isReversibleGenerator_exclGenerator`, `exclMaxTvDist`, `exclMixTime` | `ExclusionProcess.lean` |
| §1.2 Survival vector `z(t)` & Perron pair `(λ, ψ)` (`death`, `re:use`) | `ReservoirNetwork.survivalVec`, `ReservoirNetwork.spectralParam`, `ReservoirNetwork.perronVec`, `ReservoirNetwork.perron_mul_exp_le_survivalNormSq`, `ReservoirNetwork.survivalNormSq_le_card_mul_exp` | `NetworkSpectrum.lean` |
| **Theorem 1** (`th:main`, `lines 262–268`) | `tvDistVec_exclTransition_extremal_ge`, `exclMaxTvDist_ge`, `l2DivVec_exclTransition_le_prod`, `l2DivVec_exclTransition_le_mul`, `l2DivVec_exclTransition_le`, `exclMaxL2Div_le` | `MainResults.lean` |
| **Corollary 2** (`co:gap`, `lines 272–277`) | `ctmcSpectralGap_exclGenerator`, `ctmcSpectralGap_exclGenerator_of_isConnected` | `MainResults.lean` |
| **Corollary 3** (`co:width`, `lines 280–285`) | `exclMixTime_sub_le`, `exists_exclMixTime_sub_le` | `MainResults.lean` |
| **Corollary 4** (`co:cutoff`, `lines 296–302`) | `tendsto_spectralParam_mul_exclMixTime_iff`, `exclCutoff_iff_product_condition_quarter`, `hasContinuousCutoff_exclMaxTvDist_iff_product_condition`, `exclCutoff_const_rho_iff_product_condition` | `Cutoff.lean` |
| **Corollary 5** (`co:UB`, `lines 308–313`) | `exclL2MixTime_le`, `exclMixTime_le`, `exists_exclMixTime_and_l2_le` | `MainResults.lean` |
| **Corollary 6** (`co:LB`, `lines 315–320`) | `le_exclMixTime`, `exists_le_exclMixTime` | `MainResults.lean` |
| **Corollary 7** (`co:smooth`, `lines 325–332`) | `IsPerronDelocalized`, `tendsto_exclMixTime_div_of_isPerronDelocalized`, `hasContinuousCutoff_exclMaxTvDist_of_isPerronDelocalized` | `Cutoff.lean` |
| **Corollary 8** (`co:metrics`, `lines 340–350`) | `sepDistVec_exclTransition_extremal_ge`, `exclMaxSepDist_ge`, `abs_exclTransition_div_sub_one_le`, `exclMaxLinfDiv_le`, `exclMaxSepDist_le`, `two_mul_exclMaxTvDist_sq_le_exclMaxKlDiv`, `exclMaxKlDiv_le_exclMaxL2Div_sq`; `hasUnboundedContinuousCutoff_exclMaxKlDiv_of_isPerronDelocalized`, `hasUnboundedContinuousCutoff_exclMaxL2Div_of_isPerronDelocalized`, `hasContinuousCutoff_exclMaxSepDist_of_isPerronDelocalized`, `hasUnboundedContinuousCutoff_exclMaxLinfDiv_of_isPerronDelocalized` | `MainResults.lean`, `Cutoff.lean` |
| **Corollary 9** & hybrid grid (`co:ex`, `lines 354–384`) | `spectralParam_openBoxNetwork`, `perronVec_openBoxNetwork`, `spectralParam_semiOpenBoxNetwork`, `perronVec_semiOpenBoxNetwork`, `le_exclMixTime_hybridBoxNetwork`, `exclMixTime_hybridBoxNetwork_le`, `hasContinuousCutoff_exclMaxTvDist_hybridBoxNetwork`, `abs_exclMixTime_openBoxNetwork_const_sub_le`, `abs_exclMixTime_semiOpenBoxNetwork_const_sub_le`, `abs_exclMixTime_threeSideGridNetwork_sub_le` | `BoxSpectrum.lean`, `BoxCutoff.lean` |
| **Lemma 10** & **Remark 1** (`lm:L2`, `lines 456–496`) | `l2DivVec_perturbedDist_le`, `l2DivVec_perturbedDist_le_sqrt_exp_mul`, `l2DivVec_perturbedDist_le_sqrt_exp_div`, `tvDistVec_perturbedDist_le_half_sqrt`, `l2DivVec_perturbedDist_prod_extremal_eq`, `tvDistVec_perturbedDist_le_sum_meanNoiseVec` | `PerturbationBounds.lean` |
| **Lemma 11** (`lm:L1`, `lines 500–507`) | `coordCov_perturbedDist_extremal`, `div_le_tvDistVec_perturbedDist` | `PerturbationBounds.lean` |
| **Lemma 12** (`perturbation`, `lines 560–564`) | `prob_graphicalXStar_eq`, `exclTransition_eq_perturbedDist`, `exclTransition_extremal_eq_perturbedDist`, `zMarginal_noiseLaw_eq_exclTransition_zero` | `GraphicalCoupling.lean` |
| **Remark 2** (`rk:sst`, `lines 599–606`) | `absorptionTime`, `absorptionTime_isStrongStationaryTime`, `absorptionTime_isSharpStrongStationaryTime_of_const`, `sepDistVec_exclTransition_extremal_eq` | `StrongStationaryTime.lean` |
| **Lemma 13** (`lm:ND`, `lines 616–620`) | `isNegDep_vecMul_exclSemigroup`, `isNegDep_zMarginal_noiseLaw` | `NegativeDependence.lean` |
| **Lemma 14** (`reuse`, `lines 652–656`) | `exclGenerator_mulVec_coordReal`, `hasDerivAt_meanBoolVec_vecMul_exclSemigroup`, `meanNoiseVec_noiseLaw_eq_survivalVec` | `NegativeDependence.lean` |
