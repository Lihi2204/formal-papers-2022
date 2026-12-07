# Surrogate-Assisted Distributed Swarm Optimisation (`arXiv:2201.06843`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, optimization equations, and
surrogate-assisted distributed particle swarm optimization (SD-PSO) algorithm from Rohitash Chandra
and Yash Vardhan Sharma, *"Surrogate-assisted distributed swarm optimisation for computationally
expensive geoscientific models"* (`arXiv:2201.06843`, DOI:
`10.1007/s10596-023-10223-4`), proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Surrogate-assisted distributed swarm optimisation for computationally expensive geoscientific models*
- **Author(s)**: Rohitash Chandra, Yash Vardhan Sharma
- **Copyright**: Copyright © 2022 Rohitash Chandra, Yash Vardhan Sharma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.06843 (`arXiv:2201.06843`); DOI: https://doi.org/10.1007/s10596-023-10223-4
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2201.06843` is an applied computational geoscience paper containing no formal theorem or
proof environments; its mathematical content consists of the canonical PSO update equations
(Equations (1)–(2)), surrogate training batch notation (Equation (3)), surrogate prediction RMSE,
Algorithm 1, the Badlands landscape evolution fitness functions and
Continental-Margin search box (Equations (4)–(5), Table 1), and four synthetic benchmark
functions (Equations (6)–(9)). This package formalizes every compiled mathematical definition,
equation, and stage of Algorithm 1 on canonical `Mathlib` Euclidean spaces
(`EuclideanSpace ℝ (Fin d)`), together with rigorously proved structural invariants, stability
and convergence theorems, and optimization landscape properties. Empirical Python/PyTorch
experiments, Badlands simulator runs, and numerical tables/plots (Tables 2–5, Figures 1–9) are
outside the scope of formal deductive proof.

## Modules

- [`Papers/arxiv_2201_06843.lean`](Papers/arxiv_2201_06843/): Root umbrella re-exporting all
  submodules under `namespace Papers.arxiv_2201_06843`.
- [`Papers/arxiv_2201_06843/PSO.lean`](Papers/arxiv_2201_06843/PSO.lean): Canonical PSO updates (Equations (1)–(2)),
  search-box clamping, equilibrium characterizations, convex attractor representation, exact
  Jury–Lyapunov dissipation identity, and convergence across the stability strip (including the
  paper's experimental parameters `α = 0.729`, `c₁ = c₂ = 1.4`).
- [`Papers/arxiv_2201_06843/Fitness.lean`](Papers/arxiv_2201_06843/Fitness.lean): Surrogate RMSE metric properties,
  residual identity `F = F_hat + e`, Badlands topography and sediment fitness functions
  (Equations (4)–(5)), scaling comparison for the `1 / (T + J)` denominator, and the 6D
  Continental-Margin parameter box and ground-truth vector (Table 1).
- [`Papers/arxiv_2201_06843/Benchmarks.lean`](Papers/arxiv_2201_06843/Benchmarks.lean): Spherical, Rosenbrock, Ackley,
  and Rastrigin benchmark functions (Equations (6)–(9)), unique global minima, convexity vs.
  non-convexity, continuity, quadratic envelope bounds, and an explicit proof of at least
  `41 ^ n` distinct local minima for Rastrigin in `ℝ^n`.
- [`Papers/arxiv_2201_06843/Algorithm.lean`](Papers/arxiv_2201_06843/Algorithm.lean): Formalization of Algorithm 1
  (Stages 0–6) and Equation (3), proving true-fitness authenticity of `pbest`/`gbest` under
  arbitrary surrogates, monotone elitism, training-batch purity, warm-up exactness, surrogate
  evaluation savings, necessity of the Stage 1.6.1 true-fitness verification guard, inter-swarm
  exchange preservation, manager termination, ensemble dominance, and a concrete 6D Badlands
  joint non-vacuity witness.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2201_06843` |
| :--- | :--- |
| Eq. (1)–(2) (`main.tex:216-223`, , ) | `PsoCoefficients`, `psoVelocityUpdate`, `psoPositionUpdate`, `pso_universal_fixedPoint_iff`, `psoVelocityUpdate_eq_attractor`, `psoTrajectory_error_recurrence`, `psoLyapunov_step`, `psoTrajectory_tendsto_attractor` |
| Section 5.1 PSO parameters (`main.tex:631`) | `paperPsoCoefficients`, `paperPsoCoefficients_converges` |
| Box bounds, Alg. 1 Stage 1.1 (`main.tex:291, 303, 315`) | `SearchBox`, `SearchBox.MemBox`, `SearchBox.clamp`, `clamp_memBox`, `clamp_lipschitzWith`, `psoAttractor_memBox` |
| Surrogate residual & RMSE (`main.tex:234, 280`) | `rmse`, `rmse_eq_norm_div_sqrt`, `rmse_eq_zero_iff`, `rmse_triangle`, `rmse_le_of_abs_sub_le`, `rmse_surrogate_residual` |
| Eq. (3) & Alg. 1 Stages 0–6 (`main.tex:243-248, 285-403`, , ) | `TrainingSample`, `SurrogatePolicy`, `Particle`, `Swarm`, `DistributedEnsemble`, `movingAverage3`, `surrogateBlend`, `surrogateBlend_error_le`, `SwarmAuthentic`, `EnsembleAuthentic`, `initSwarm`, `initSwarm_authentic`, `initEnsemble`, `initEnsemble_authentic`, `particleStep`, `particleStep_preserves_authentic`, `particleStep_pbestFitness_antitone`, `particleStep_gbestFitness_antitone`, `particleStep_trueEvals_le`, `particleStep_surrogate_saves_eval`, `particleStep_warmup_uses_true`, `unverified_surrogate_corrupts_pbest`, `exchangeSwarmParticles`, `exchangeSwarmParticles_preserves_authentic`, `exchangeSwarmParticles_gbestFitness_le`, `collectGlobalTrainingData`, `collectGlobalTrainingData_pure`, `signalTermination`, `signalTermination_iterate_zero`, `ensembleBest`, `ensembleBest_authentic_and_le`, `nonvacuity_sdpso_badlands` |
| Table 1 Badlands CM bounds (`main.tex:515-536`, ) | `badlandsCmLower`, `badlandsCmUpper`, `badlandsCmBox`, `badlandsCmTrueVector`, `badlandsCmTrueVector_strict_interior`, `badlandsCmTrueVector_memBox` |
| Eq. (4) Topography fitness (`main.tex:571-573`) | `topographyFitness`, `topographyFitness_nonneg`, `topographyFitness_eq_zero_iff`, `topographyFitness_synthetic_global_min` |
| Eq. (5) Sediment fitness (`main.tex:581-583`) | `sedimentFitness`, `sedimentFitnessNormalized`, `sedimentFitness_eq_zero_iff`, `sedimentFitness_eq_mul_normalized`, `sedimentFitness_exceeds_constant_error_witness` |
| Eq. (6) Spherical (`main.tex:608-610`) | `spherical`, `spherical_eq_norm_sq`, `spherical_eq_zero_iff`, `spherical_isMinOn_zero`, `strictConvexOn_spherical` |
| Eq. (7) Rosenbrock (`main.tex:614-616`) | `rosenbrock`, `rosenbrock_nonneg`, `rosenbrock_eq_zero_iff_two`, `rosenbrock_eq_zero_imp_idempotent`, `rosenbrock_std_eq_zero_iff`, `rosenbrock_not_convexOn` |
| Eq. (8) Ackley (`main.tex:620-622`) | `ackley`, `ackley_zero`, `ackley_nonneg`, `ackley_eq_zero_iff`, `ackley_lt_bound`, `ackley_neg`, `continuous_ackley` |
| Eq. (9) Rastrigin (`main.tex:626-628`) | `rastrigin`, `rastrigin_eq_sum`, `rastrigin_nonneg`, `rastrigin_eq_zero_iff`, `rastrigin_bounds`, `continuous_rastrigin`, `rastrigin_not_convexOn`, `rastrigin_localMin_in_cell`, `rastrigin_many_localMin` |

## Formalization Notes

1. **Equation (5) sediment fitness denominator (`main.tex:582`, `arXiv:2201.06843`)**: The printed
   expression writes `1 / (T + J)` outside a double sum over `T` time slices and `J` spatial
   locations (`T * J` summands), whereas standard 2D RMSE divides by `T * J`. Both the literal
   formula (`Papers.arxiv_2201_06843.sedimentFitness`) and the standard `1 / (T * J)`
   normalization (`Papers.arxiv_2201_06843.sedimentFitnessNormalized`) are formalized;
   `Papers.arxiv_2201_06843.sedimentFitness_eq_mul_normalized` gives their exact scaling factor
   `√((T * J) / (T + J))`, and
   `Papers.arxiv_2201_06843.sedimentFitness_exceeds_constant_error_witness` shows on a `3 × 3`
   grid with constant unit residual that `sedimentFitnessNormalized = 1` whereas the literal
   formula evaluates to `√(3 / 2) > 1`.
2. **Equation (7) Rosenbrock indexing and unspecified parameters (`main.tex:615, 621`, `arXiv:2201.06843`)**:
   Equation (7) prints the sum up to `n` while referencing `x_{i+1}` (and omits the closing
   bracket `]`). The formalization uses the standard `n - 1` adjacent-pair index set `Fin (n - 1)`
   in `Papers.arxiv_2201_06843.rosenbrock`. Since the numerical constants `(a, b)` in
   Equation (7) and `(a, b, c)` in Equation (8) are not explicitly listed in Section 5.1, both
   functions retain explicit scalar parameters; `rosenbrock_eq_zero_imp_idempotent` shows that
   for `n ≥ 3` and `b > 0`, `rosenbrock a b` attains `0` only when `a ∈ {0, 1}` (recovering the
   standard unique global minimizer `(1, …, 1)` at `a = 1`).
3. **Algorithm 1 evaluation counter placement (`main.tex:313, 345`, `arXiv:2201.06843`)**:
   In Algorithm 1, `Increment evals += pop_size` is indented inside the
   per-particle loop `For each i until pop_size`, which would advance `evals` by `pop_size^2`
   per generation rather than `pop_size`. In `Papers.arxiv_2201_06843.particleStep`, each
   individual particle update increments `evals` by `1`, matching one evaluation per particle
   (`pop_size` per generation).
