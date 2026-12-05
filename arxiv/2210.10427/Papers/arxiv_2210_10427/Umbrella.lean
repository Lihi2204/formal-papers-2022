module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oriane Blondel, "A note on the antisymmetry
   in the speed of a random walk in reversible dynamic random environment", arXiv:2210.10427,
   https://arxiv.org/abs/2210.10427, DOI: https://doi.org/10.1214/23-ecp514. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_10427.Environments
public import Papers.arxiv_2210_10427.DiscreteWalk
public import Papers.arxiv_2210_10427.DiscreteAntisymmetry
public import Papers.arxiv_2210_10427.ContinuousWalkDefs
public import Papers.arxiv_2210_10427.SampledEnvironment
public import Papers.arxiv_2210_10427.JumpCoupling
public import Papers.arxiv_2210_10427.ContinuousAntisymmetry
public import Papers.arxiv_2210_10427.MirrorSymmetry
public import Papers.arxiv_2210_10427.PoissonRefreshEnv
public import Papers.arxiv_2210_10427.NonMirrorEnv
public import Papers.arxiv_2210_10427.DiscreteWitness
public import Papers.arxiv_2210_10427.ContinuousWitnessSpeed
public import Papers.arxiv_2210_10427.ContinuousWitness
public import Papers.arxiv_2210_10427.SamplingCounterexample

namespace Papers.arxiv_2210_10427

/-!
# Antisymmetry in the Speed of a Random Walk in a Reversible Dynamic Random Environment

Complete Lean 4 formalization of Oriane Blondel, *"A note on the antisymmetry in the speed of a
random walk in reversible dynamic random environment"*, `arXiv:2210.10427`,
`DOI: 10.1214/23-ecp514`, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Environment & walk definitions** (`Environments`, `DiscreteWalk`, `ContinuousWalkDefs`):
  - `IsStationaryDiscreteEnv`, `IsReversibleDiscreteEnv`, `IsStationaryContEnv`,
    `IsReversibleContEnv`: space-time shift invariance and finite-horizon time reversibility for
    Boolean spin environments on `ℤ`.
  - `discreteWalk`, `backwardWalk`: forward `ε`-random walk `(X^{x,ε}_n)_{n ∈ ℕ}` and backward
    coupled walk `(\widehat{X}_n)_{n ≤ N}` in discrete time.
  - `contWalk`, `contJumpWalk`, `sigmaEnv`: continuous-time `ε`-random walk `(X^{x,ε}_t)_{t ≥ 0}`
    driven by a unit-rate Poisson process `M`, its embedded discrete-time jump skeleton, and the
    Poisson-sampled discrete environment `σ_n = η_{T_n}`.
- **Discrete-time antisymmetry** (`DiscreteAntisymmetry`):
  - `identDistrib_rev_backwardWalk_discreteWalk`: time-reversed backward walk
    `(\widehat{X}_{N - n})_{n ≤ N}` has the law of `(X^{x,-ε}_n)_{n ≤ N}` (repaired Lemma 1).
  - `noncrossing_discreteWalk`: deterministic non-crossing property
    `(\widehat{X}_0 - X_0)(\widehat{X}_N - X_N) ≥ 0` when parity agrees (Lemma 2).
  - `discrete_antisymmetry`, `discrete_speed_ne_zero_iff`: `v(-ε) = -v(ε)` and `v(ε) ≠ 0 ↔
    v(-ε) ≠ 0` under a weak law of large numbers (Theorem 1, discrete setting).
- **Continuous-time antisymmetry** (`SampledEnvironment`, `JumpCoupling`, `ContinuousAntisymmetry`):
  - `isStationaryDiscreteEnv_sigmaEnv`, `isReversibleDiscreteEnv_sigmaEnv`: stationarity and
    reversibility of the Poisson-sampled environment `σ_n = η_{T_n}` (Lemma 3(1)).
  - `identDistrib_contWalk_occurrenceTime_eq_succ`: `(X^ε_{T_n})_{n ∈ ℕ}` equals
    `(\widetilde{X}^ε_{n+1})_{n ∈ ℕ}` in law (repaired Lemma 3(2)).
  - `tendstoInMeasure_contWalk_iff_discreteWalk`: weak-LLN equivalence between `X^ε_t / t` and
    `\widetilde{X}^ε_n / n` (Lemma 3(3)).
  - `continuous_antisymmetry`, `continuous_speed_ne_zero_iff`: `v(-ε) = -v(ε)` and `v(ε) ≠ 0 ↔
    v(-ε) ≠ 0` in continuous time (Theorem 1, continuous setting).
- **Symmetries, counterexamples, and non-vacuity witnesses** (`MirrorSymmetry`,
  `PoissonRefreshEnv`, `NonMirrorEnv`, `DiscreteWitness`, `ContinuousWitness`,
  `SamplingCounterexample`):
  - `discrete_antisymmetry_iff_mirror_speed`, `exists_async_crossing_witness`: equivalence with
    mirror-reflected speed and crossing counterexample for site-wise asynchronous Poisson clocks.
  - `exists_dynamic_non_mirror_symmetric_env`, `exists_dynamic_cont_non_mirror_symmetric_env`:
    dynamic, stationary, reversible environments lacking mirror symmetry.
  - `exists_discrete_antisymmetry_witness`, `exists_continuous_antisymmetry_witness`: dynamic
    stationary reversible environments with nonzero asymptotic speeds `v(1/4) = 1/4` and
    `v(-1/4) = -1/4`.
  - `counterexample_non_rightContinuous_sigmaEnv`: non-measurability of `σ_0 = η_{T_0}` when
    right-continuity of `η` is omitted.
-/

end Papers.arxiv_2210_10427
