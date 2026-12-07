# Lean 4 Formalization of `arXiv:2210.10427`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `antisymmetry.tex` of Oriane Blondel, *"A note on the antisymmetry in the speed of a random walk in reversible dynamic random environment"*, `arXiv:2210.10427` (`DOI: 10.1214/23-ecp514`).

### Note 1: Missing Time-Reversal Index in Lemma 1 (lines 196–198)

- **Source statement**: For a fixed horizon $N \in \mathbb{N}$ and starting position $x \in \mathbb{Z}$, the backward walk $(\widehat X_n)_{n \le N}$ is defined by $\widehat X_N = x$ and $\widehat X_{N-n-1} = y - A^\varepsilon_{y,N-n}$ whenever $\widehat X_{N-n} = y$. Lemma 1 (lines 196–198) states:
  $$(\widehat X_n)_{n \le N} \overset{(d)}{=} (X^{x,-\varepsilon}_n)_{n \le N}.$$
- **Note**: As written without reversing the time index on the left-hand side, the distributional identity does not hold for any $N \ge 1$ and $\varepsilon \in (-1/2, 1/2)$. At index $n = N$, $\widehat X_N = x$ deterministically, whereas $X^{x,-\varepsilon}_N$ is a non-degenerate random variable (for instance, on the constant all-occupied environment $\eta_k(y) \equiv 1$ at $\varepsilon = 0$, $x = 0$, $X^{0,0}_N$ has distribution $\mathrm{Binomial}(N, 1/2)$ shifted to $\{-N, \dots, N\}$, so $\mathbb{P}(X^{0,0}_N = 0) < 1 = \mathbb{P}(\widehat X_N = 0)$).
- **Formal counterexample**: `Papers.arxiv_2210_10427.erratum_backwardWalk_unreversed_ne` in `Papers/arxiv-2210.10427/DiscreteAntisymmetry.lean` constructs the stationary, reversible all-occupied environment with i.i.d. uniform coin flips at $\varepsilon = 0$, $x = 0$, and proves that for every $N > 0$, the laws of $(\widehat X_n)_{n \le N}$ and $(X^{0,0}_n)_{n \le N}$ are unequal.
- **Formalized statement**: Reversing the time index on the backward walk gives the true identity
  $$(\widehat X_{N-n})_{n \le N} \overset{(d)}{=} (X^{x,-\varepsilon}_n)_{n \le N},$$
  proved in `Papers.arxiv_2210_10427.identDistrib_rev_backwardWalk_discreteWalk` (`Papers/arxiv-2210.10427/DiscreteAntisymmetry.lean`), which is also the exact identity used in the proof of Theorem 1 (line 228, where $\widehat X_0$ plays the role of $X^{x,-\varepsilon}_N$).

### Note 2: Off-by-One Jump Index in Lemma 3(2) (line 248)

- **Source statement**: In Section 2.3 (lines 174–180), $(T_n)_{n \in \mathbb{N}}$ is a unit-rate Poisson point process on $\mathbb{R}_+$ (with $0 < T_0 < T_1 < \cdots$ almost surely), and $(X^{x,\varepsilon}_t)_{t \ge 0}$ starts at $X^{x,\varepsilon}_0 = x$ and jumps at each arrival time $t = T_n$ (so $t \mapsto X^{x,\varepsilon}_t$ is right-continuous with left limits, and $X^{x,\varepsilon}_{T_n}$ is the post-jump position at $T_n$). Lemma 3(2) (line 248) states:
  $$(X^{\varepsilon}_{T_n})_{n \in \mathbb{N}} \text{ is equal in distribution to } \widetilde X^\varepsilon,$$
  where $\widetilde X^\varepsilon = (\widetilde X^\varepsilon_n)_{n \in \mathbb{N}}$ is the discrete-time $\varepsilon$-random walk started at $\widetilde X^\varepsilon_0 = 0$ on the sampled environment $\sigma_n = \eta_{T_n}$.
- **Note**: At $n = 0$, $\widetilde X^\varepsilon_0 = 0$ deterministically, whereas $T_0 > 0$ almost surely and $X^\varepsilon_{T_0} \in \{-1, +1\}$ already incorporates the first jump at time $T_0$.
- **Formal counterexample**: `Papers.arxiv_2210_10427.erratum_contWalk_sampled_unshifted_ne` in `Papers/arxiv-2210.10427/JumpCoupling.lean` constructs the stationary, reversible, right-continuous all-occupied continuous-time environment at $\varepsilon = 0$, $x = 0$, and proves that $(X^0_{T_n})_{n \in \mathbb{N}}$ and $(\widetilde X^0_n)_{n \in \mathbb{N}}$ do not have the same distribution.
- **Formalized statement**: Shifting the discrete-time index by one gives the true distributional identity
  $$(X^{\varepsilon}_{T_n})_{n \in \mathbb{N}} \overset{(d)}{=} (\widetilde X^\varepsilon_{n+1})_{n \in \mathbb{N}},$$
  proved in `Papers.arxiv_2210_10427.identDistrib_contWalk_occurrenceTime_eq_succ` (`Papers/arxiv-2210.10427/JumpCoupling.lean`), which preserves the weak law of large numbers equivalence in Lemma 3(3) since $\widetilde X^\varepsilon_{n+1} / n$ and $\widetilde X^\varepsilon_{n+1} / (n+1)$ have the same limit in probability.

## Source & Attribution

- **Title**: *A note on the antisymmetry in the speed of a random walk in reversible dynamic random environment*
- **Author(s)**: Oriane Blondel
- **Copyright**: Copyright © 2023 Oriane Blondel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.10427 (`arXiv:2210.10427v2`); DOI: https://doi.org/10.1214/23-ecp514; Electronic Communications in Probability
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes Oriane Blondel's paper *"A note on the antisymmetry in the speed of a random walk in reversible dynamic random environment"* (`arXiv:2210.10427`, `DOI: 10.1214/23-ecp514`, compiled source `antisymmetry.tex` and Figure 1 `rw.pdf`). All definitions, intermediate lemmas, main theorems, remarks, counterexamples, and non-vacuity witnesses are proved entirely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

### Scope of Formalization

1. **Setting & Constructions (Section 2)**:
   - Discrete-time ($\mathbb{L} = \mathbb{N}$) and continuous-time ($\mathbb{L} = \mathbb{R}_+$) Boolean spin environments $\eta = (\eta_t(x))_{(x,t) \in \mathbb{Z} \times \mathbb{L}}$ on $\{0,1\}^{\mathbb{Z}}$ with space-time shift stationarity (`IsStationaryDiscreteEnv`, `IsStationaryContEnv`) and finite-horizon time-reversibility (`IsReversibleDiscreteEnv`, `IsReversibleContEnv`).
   - Dyadic right-limit joint measurability (`measurable_uncurry_of_isRightContinuous`) for right-continuous continuous-time environments.
   - Discrete-time $\varepsilon$-random walk $(X^{x,\varepsilon}_n)_{n \in \mathbb{N}}$ (`discreteWalk`) with transition probabilities matching Figure 1 (`rw.pdf`: jump $+1$ with probability $1/2 + \varepsilon$ on occupied sites $\eta_n(y) = 1$ and $1/2 - \varepsilon$ on empty sites $\eta_n(y) = 0$, formalized in `prob_discreteDir_*`).
   - Continuous-time $\varepsilon$-random walk $(X^{x,\varepsilon}_t)_{t \ge 0}$ (`contWalk`) driven by an independent unit-rate Poisson random measure $M$ on $\mathbb{R}_+$ (`IsPoissonRandomMeasure P M nnvolume`) and i.i.d. $\mathcal{U}([0,1])$ variables $(U_n)_{n \in \mathbb{N}}$.

2. **Discrete-Time Antisymmetry (Section 3)**:
   - Backward walk $(\widehat X_n)_{n \le N}$ (`backwardWalk`) coupled to the same jump-direction field $A^\varepsilon$, and the repaired time-reversed distributional identity $(\widehat X_{N-n})_{n \le N} \overset{(d)}{=} (X^{x,-\varepsilon}_n)_{n \le N}$ (`identDistrib_rev_backwardWalk_discreteWalk`; see `## Formalization Notes`).
   - Deterministic non-crossing lemma $(\widehat X_0 - X_0)(\widehat X_N - X_N) \ge 0$ (`noncrossing_discreteWalk`).
   - Main discrete-time theorem $v(-\varepsilon) = -v(\varepsilon)$ (`discrete_antisymmetry`) and non-vanishing speed equivalence $v(\varepsilon) \ne 0 \iff v(-\varepsilon) \ne 0$ (`discrete_speed_ne_zero_iff`).

3. **Continuous-Time Antisymmetry (Section 4)**:
   - Poisson-sampled discrete environment $\sigma_n = \eta_{T_n}$ (`sigmaEnv`), proving stationarity and reversibility of $\sigma$ (`isStationaryDiscreteEnv_sigmaEnv`, `isReversibleDiscreteEnv_sigmaEnv`, Lemma 3(1)).
   - Repaired jump-time coupling $(X^\varepsilon_{T_n})_{n \in \mathbb{N}} \overset{(d)}{=} (\widetilde X^\varepsilon_{n+1})_{n \in \mathbb{N}}$ (`identDistrib_contWalk_occurrenceTime_eq_succ`, Lemma 3(2); see `## Formalization Notes`).
   - Weak law of large numbers equivalence between $X^\varepsilon_t / t$ and $\widetilde X^\varepsilon_n / n$ via renewal counting (`tendstoInMeasure_contWalk_iff_discreteWalk`, Lemma 3(3)).
   - Main continuous-time theorem $v(-\varepsilon) = -v(\varepsilon)$ (`continuous_antisymmetry`) and non-vanishing speed equivalence (`continuous_speed_ne_zero_iff`).

4. **Remarks, Counterexamples, and Non-Vacuity Witnesses**:
   - Equivalence between $v(-\varepsilon) = -v(\varepsilon)$ and equal speed of the $\varepsilon$-walk in $\eta$ and in its spatial mirror image $x \mapsto -x$ (`discrete_antisymmetry_iff_mirror_speed`, Section 1, line 86).
   - Trajectory-crossing counterexample for site-wise asynchronous Poisson clocks (`exists_async_crossing_witness`, Section 3 Remark, lines 237–239).
   - Dynamic, stationary, time-reversible environments in both discrete and continuous time that lack mirror symmetry (`exists_dynamic_non_mirror_symmetric_env`, `exists_dynamic_cont_non_mirror_symmetric_env`, Section 1, line 86).
   - Joint non-vacuity witnesses in discrete and continuous time (`exists_discrete_antisymmetry_witness`, `exists_continuous_antisymmetry_witness`) exhibiting dynamic, stationary, reversible environments with nonzero asymptotic speeds $v(1/4) = 1/4$ and $v(-1/4) = -1/4$.
   - Necessity of right-continuity of $\eta$ for measurability of $\sigma_n = \eta_{T_n}$ (`counterexample_non_rightContinuous_sigmaEnv`, proving $\sigma_0 = \eta_{T_0}$ is non-measurable).

### Typographic Clarifications in `antisymmetry.tex`

In addition to the two distributional index formalization notes documented with formal counterexamples in `## Formalization Notes`, three minor typographic slips in `antisymmetry.tex` are resolved transparently in the definitions:
- **Line 152**: $X^{x,\varepsilon}_{n+1} = y + A^\varepsilon_{x,n}$ evaluates the arrow at the current position $y$ ($A^\varepsilon_{y,n}$), matching line 190 ($y - A^\varepsilon_{y,N-n}$).
- **Line 177**: the condition $y \notin \{T_n, n \in \mathbb{N}\}$ refers to the time variable $t \notin \{T_n, n \in \mathbb{N}\}$.
- **Line 228**: in the event $E$, $\frac{\widehat X_0}{N} - x \ge v(-\varepsilon) - \delta/4$ stands for $\frac{\widehat X_0 - x}{N} \ge v(-\varepsilon) - \delta/4$.

## Section-to-Module Mapping

| Source Reference (`antisymmetry.tex`) | Lean Module | Key Declarations |
|---|---|---|
| Aggregator | `Papers/arxiv-2210.10427.lean` | Public re-exports of all 14 modules |
| Sec. 2.1 (L124–138) | `Papers/arxiv-2210.10427/Environments.lean` | `IsStationaryDiscreteEnv`, `IsReversibleDiscreteEnv`, `IsStationaryContEnv`, `IsReversibleContEnv`, `measurable_uncurry_of_isRightContinuous` |
| Fig. 1, Sec. 2.2 (L139–155) | `Papers/arxiv-2210.10427/DiscreteWalk.lean` | `discreteDir`, `discreteArrow`, `discreteWalk`, `backwardWalk`, `even_discreteWalk_sub`, `identDistrib_discreteWalk_sub` |
| Sec. 3, Lemmas 1–2, Thm. 1 (discrete) | `Papers/arxiv-2210.10427/DiscreteAntisymmetry.lean` | `identDistrib_rev_backwardWalk_discreteWalk`, `erratum_backwardWalk_unreversed_ne`, `noncrossing_discreteWalk`, `discrete_antisymmetry`, `discrete_speed_ne_zero_iff` |
| Sec. 2.3 (L156–181) | `Papers/arxiv-2210.10427/ContinuousWalkDefs.lean` | `poissonOccTime`, `sigmaEnv`, `contWalkAtJump`, `contWalk`, `contJumpWalk`, `discreteWalkSingle`, `ae_contWalk_path_properties` |
| Sec. 4, Lemma 3(1) (L246–247) | `Papers/arxiv-2210.10427/SampledEnvironment.lean` | `isStationaryDiscreteEnv_sigmaEnv`, `isReversibleDiscreteEnv_sigmaEnv` |
| Sec. 4, Lemma 3(2) (L248) | `Papers/arxiv-2210.10427/JumpCoupling.lean` | `identDistrib_discreteWalkSingle_discreteWalk`, `identDistrib_contWalk_occurrenceTime_eq_succ`, `erratum_contWalk_sampled_unshifted_ne` |
| Sec. 4, Lemma 3(3), Thm. 1 (continuous) | `Papers/arxiv-2210.10427/ContinuousAntisymmetry.lean` | `tendstoInMeasure_contWalk_iff_contJumpWalk`, `tendstoInMeasure_contWalk_iff_discreteWalk`, `continuous_antisymmetry`, `continuous_speed_ne_zero_iff` |
| Fig. 1, Sec. 1 (L86), Sec. 3 Remark (L237–239) | `Papers/arxiv-2210.10427/MirrorSymmetry.lean` | `prob_discreteDir_*`, `mirrorConfig`, `discrete_antisymmetry_iff_mirror_speed`, `discrete_antisymmetry_of_mirrorInvariant`, `exists_async_crossing_witness` |
| Sec. 1–2 (continuous stationary reversible carrier) | `Papers/arxiv-2210.10427/PoissonRefreshEnv.lean` | `poissonRefreshEnv`, `isPoissonRandomMeasure_poissonRefreshEnv`, `isStationaryContEnv_poissonRefreshEnv`, `isReversibleContEnv_poissonRefreshEnv` |
| Sec. 1 (L86, non-mirror-symmetric reversible environments) | `Papers/arxiv-2210.10427/NonMirrorEnv.lean` | `asymRule`, `asymRule_not_mirror_invariant`, `exists_dynamic_non_mirror_symmetric_env`, `exists_dynamic_cont_non_mirror_symmetric_env` |
| Sec. 1 & 3 (joint non-vacuity witness, discrete) | `Papers/arxiv-2210.10427/DiscreteWitness.lean` | `integral_discreteDir_eq`, `tendstoInMeasure_of_variance_bound`, `exists_discrete_antisymmetry_witness` |
| Sec. 1 & 4 (continuous witness speed bound) | `Papers/arxiv-2210.10427/ContinuousWitnessSpeed.lean` | `isPoissonRandomMeasure_nnrealExp_pi`, `tendstoInMeasure_contWalk_witness` |
| Sec. 1 & 4 (joint non-vacuity witness, continuous) | `Papers/arxiv-2210.10427/ContinuousWitness.lean` | `exists_continuous_antisymmetry_witness` |
| Sec. 2.1 & 4 (right-continuity necessity for measurability of `σ_n`) | `Papers/arxiv-2210.10427/SamplingCounterexample.lean` | `counterexample_non_rightContinuous_sigmaEnv` |
