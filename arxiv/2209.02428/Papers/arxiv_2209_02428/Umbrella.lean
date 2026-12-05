module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benshun Yin, Zhiyong Chen, Meixia Tao,
   "Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning",
   arXiv:2209.02428 (v1), https://arxiv.org/abs/2209.02428. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_02428.ConvergenceIteration
public import Papers.arxiv_2209_02428.ConvergenceTheorem
public import Papers.arxiv_2209_02428.ErrataAndWitnesses
public import Papers.arxiv_2209_02428.PredictiveGanMoo
public import Papers.arxiv_2209_02428.SystemModel

/-!
# Predictive GAN-Powered Multi-Objective Optimization for Hybrid Federated Split Learning

Root export for the Lean 4 formalization of:

> Benshun Yin, Zhiyong Chen, Meixia Tao,
> *Predictive GAN-powered Multi-Objective Optimization for Hybrid Federated Split Learning*,
> `arXiv:2209.02428v1` (2022).

## Scope and Axioms

All formalized definitions, system feasibility guarantees, convergence bounds, NSGA-III/Algorithm 2
multi-objective selection results, GAN/covariance results, hypervolume evaluations, and errata
counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s. Algorithm 1's outer heuristic neural/genetic training loop and Section 5
empirical simulation measurements are excluded (while all mathematical sub-procedures of Algorithm 1
are formalized).

## Modules

- `Papers.arxiv_2209_02428.SystemModel`: Section 2 HFSL system model, adaptive frequencies, and
  constrained bi-objective formulation.
- `Papers.arxiv_2209_02428.ConvergenceIteration`: Section 2/3 iterate sequences, global
  smoothness inheritance, and Lemma 1.
- `Papers.arxiv_2209_02428.ConvergenceTheorem`: Section 3.2–3.3 and Appendix B PL inequality,
  repaired Theorem 1, and round complexity.
- `Papers.arxiv_2209_02428.PredictiveGanMoo`: Section 4 Pareto dominance, NSGA-III cutoff
  selection, Algorithm 2 reference-line filtering, GAN losses/covariance, and Section 5.2
  Hypervolume indicator.
- `Papers.arxiv_2209_02428.ErrataAndWitnesses`: Compiling counterexamples for
  `README.md#formalization-notes` and
  joint non-vacuity witnesses on `EuclideanSpace ℝ (Fin 2)` and a 2-worker HFSL system.
-/

@[expose] public section

namespace Papers.arxiv_2209_02428

end Papers.arxiv_2209_02428
