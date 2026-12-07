module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ruzayqat, Neil K. Chada, Ajay Jasra,
   "Unbiased Estimation Using Underdamped Langevin Dynamics", arXiv:2206.07202,
   https://arxiv.org/abs/2206.07202, DOI: https://doi.org/10.1137/22m1503385. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_07202.Defs
public import Papers.arxiv_2206_07202.Assumptions
public import Papers.arxiv_2206_07202.SingleLevelKernels
public import Papers.arxiv_2206_07202.CoupledIncrementKernels
public import Papers.arxiv_2206_07202.CrossLevelRepair
public import Papers.arxiv_2206_07202.MainTheorem
public import Papers.arxiv_2206_07202.ComplexityRegimes
public import Papers.arxiv_2206_07202.BenchmarkModels
public import Papers.arxiv_2206_07202.AlgorithmicSynthesis
public import Papers.arxiv_2206_07202.PhaseSpaceWitness
public import Papers.arxiv_2206_07202.ErratumCounterexamples

/-!
# Unbiased Estimation Using Underdamped Langevin Dynamics (`arXiv:2206.07202v2`)

Umbrella module exporting the formalization of Hamza Ruzayqat, Neil K. Chada, and Ajay Jasra,
*Unbiased Estimation Using Underdamped Langevin Dynamics* (`arXiv:2206.07202v2`,
DOI `https://doi.org/10.1137/22m1503385`, *SIAM Journal on Scientific Computing*, 2023;
`ub_under_damped_06_10.tex`), proved under standard Lean axioms.

## Module map

* `Papers.arxiv_2206_07202.Defs`: function spaces, observables, continuous/discretized ULD
  kernels, Lyapunov primitives, and four-tuple closeness sets (Sections 2.1–2.2, 3.1).
* `Papers.arxiv_2206_07202.SingleLevelKernels`: conditional maximal couplings and single-level
  coupled ULD Markov chains (`\check{Q}_l`, `\check{P}_l`, `\check{K}_l`, `\overline{\nu}_l`,
  Sections 2.3–2.4.2, Algorithms 2–3).
* `Papers.arxiv_2206_07202.Assumptions`: four-chain lagged initialization
  `\overline{\nu}_{l,l-1}`, standing assumptions `(A1)`–`(A5)`, and Appendix A moment estimates
  (Sections 2.4.3, 3.1, App. A).
* `Papers.arxiv_2206_07202.CoupledIncrementKernels`: dyadic noise concatenation, cross-level
  coupled kernels (`\overline{K}_{l,l-1}`, `\check{Q}_{l,l-1}`, `\check{P}_{l,l-1}`,
  `\check{K}_{l,l-1}`), both-levels faithfulness, and increment unbiasedness (Section 2.4.3,
  Algorithms 4–6).
* `Papers.arxiv_2206_07202.CrossLevelRepair`: `crossLevelBall` / `AssumptionA5Cross` repair and
  `n = 0` all-pairs impossibility proof on the harmonic-oscillator Gibbs target.
* `Papers.arxiv_2206_07202.MainTheorem`: multilevel product space, single-term and time-averaged
  estimators, Proposition 3.1, and Remark 3.1 (Sections 2.4.1, 2.4.4, 3.3).
* `Papers.arxiv_2206_07202.ComplexityRegimes`: `O(1 + ε_tol⁻²)` MSE–cost and high-probability
  finite-cost complexity regimes (Sections 3.3, 4.4).
* `Papers.arxiv_2206_07202.BenchmarkModels`: Bayesian logistic regression, quartic double-well,
  and 3D periodic lattice Ginzburg–Landau models (Sections 4.1–4.3).
* `Papers.arxiv_2206_07202.AlgorithmicSynthesis`: end-to-end Algorithm 1 instantiation across the
  coupled ULD Markov chains and benchmark target models (Section 2.4.4, Sections 3.3, 4.1–4.3).
* `Papers.arxiv_2206_07202.PhaseSpaceWitness`: concrete 4D `PhaseSpace (Fin 2)` joint non-vacuity
  witness simultaneously realizing `(A1)`–`(A4)`, `AssumptionA5Cross`, and the end-to-end bounds.
* `Papers.arxiv_2206_07202.ErratumCounterexamples`: `PhaseSpace (Fin 2)` counterexamples refuting
  Proposition 3.1 / Appendix A without `(A5)` and Algorithm 1 with distinct `(u₀, uTilde₀)`.
-/

public section

namespace Papers.arxiv_2206_07202

end Papers.arxiv_2206_07202
