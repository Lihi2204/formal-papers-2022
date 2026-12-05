# Formalization of `arXiv:2206.11738`

Lean 4 formalization of Alex Infanger and Peter W. Glynn,
*On Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous State Space Markov Chains and Processes* (`arXiv:2206.11738`, 2022).

## Formalization Notes

Mathematical discrepancies identified in the compiled source of Alex Infanger and Peter W. Glynn,
*On Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous State Space Markov Chains and Processes* (`arXiv:2206.11738`, `FixedStateConvergence-input.tex`).

### 1. Missing upper bound on $r$ over $C$ in Assumption A4 / Theorem 4 (Repairable)

- **Location**: `FixedStateConvergence-input.tex:361-367` (`assumption::Markov-jump-process-Lyapunov-assumption`), `FixedStateConvergence-input.tex:378-383` (`thm::Markov-jump-process-fixed-state-convergence`), and `FixedStateConvergence-input.tex:390-395`.
- **Issue**: Condition (ii) of Assumption A4 constrains the weight function $r : S \to [1, \infty)$ only on $C^c$ via $(Qg)(x) \le -r(x)$, while Condition (i) bounds $\sup_{x \in C} [\beta(x) g(x) + \beta^{-1}(x) + g(x) + \beta(x)(Rg)(x)] < \infty$ without bounding $r(x)$ on $C$. Similarly, the constant $c = \sup_{x \in C} [\beta(x) g(x) + \beta(x)(Rg)(x)]$ on line 394 omits $r(x)$, so eq. (4.2) is not guaranteed to be a local supermartingale on $C$, and $r$ need not even be $\pi$-integrable or $\pi_n$-integrable.
- **Counterexample (formalized under standard Lean axioms)**: `Papers.arxiv_2206_11738.counterexample_literal_theorem_4` in `Papers/arxiv_2206_11738/MarkovJumpProcess.lean`. On $S = \mathbb{R}$ with $C = (0, 1)$, $A_n = (-(n + 2), n + 2)$, $\beta(x) \equiv 1$, $\phi = \nu = \mathrm{Unif}(0, 1)$, $\psi = \sum_{k=0}^\infty 2^{-(k+1)} \mathrm{Unif}(k + 2, k + 3)$, embedded kernel $R(x, \cdot) = \frac{1}{2}\phi + \frac{1}{2}\psi$ for $x \in C$ and $R(x, \cdot) = \phi$ for $x \notin C$ (so $R(x, \{x\}) = 0$ everywhere), $g = I_{C^c}$, $\lambda = \frac{1}{2}$, and $r(x) = x^{-1}$ on $C$ and $1$ on $C^c$:
  - Every hypothesis of literal Assumption A4 (`Papers.arxiv_2206_11738.JumpProcessLyapunovLiteral`), non-explosiveness (`IsNonExplosiveJump`), and $\int_{A_1} g \, d\nu = 0 < \infty$ holds.
  - The untruncated jump process has unique stationary distribution $\pi = \frac{2}{3}\phi + \frac{1}{3}\psi$, and for every $n \ge 0$ the truncated-augmented jump process has unique stationary distribution $\pi_n = \frac{2}{3 - 2^{-n}}\phi + \frac{1}{3 - 2^{-n}}\psi|_{A_n}$.
  - Yet $r \notin L^1(\pi)$, $r \notin L^1(\pi_n)$ for all $n$, and for every $n \ge 0$ and every $B \in \mathbb{R}$ there exists a bounded measurable function $f$ with $|f| \le r$ such that $\bigl|\int f \, d\pi_n - \int f \, d\pi\bigr| > B$ (using $f_K(x) = x^{-1} I_{(K^{-1}, 1)}(x)$ for large $K$).
- **Formalization**: Add $\sup_{x \in C} r(x) < \infty$ to Assumption A4 (`Papers.arxiv_2206_11738.JumpProcessLyapunov`). Under this hypothesis, Theorem 4 holds in full generality and is proved in `Papers.arxiv_2206_11738.theorem_4_markov_jump_process_convergence` (along with the unbounded-rate witness `Papers.arxiv_2206_11738.witness_theorem_4` where $\beta(x) = r(x) = 1 + |x|$).

### 2. Minor algebraic typo in the proof of Section 3 (Theorem 3 holds as stated)

- **Location**: `FixedStateConvergence-input.tex:318-326`.
- **Note**: In the informal derivation of the finite mean cycle $r$-reward bound for Section 3, $P_x(\tau > S_1(C) + m)$ is written as $\lambda$ instead of $1 - \lambda$, yielding $\gamma \le (m + 1)s + \gamma\lambda$ and $\gamma \le (m + 1)s/(1 - \lambda)$ rather than $\gamma \le (m + 1)s + (1 - \lambda)\gamma$ and $\gamma \le (m + 1)s/\lambda$. Theorem 3 (`thm::m-step-minorization-convergence`) itself is true as stated and is proved without modification in `Papers.arxiv_2206_11738.theorem_3_m_step_minorization_convergence`.

## Source & Attribution

- **Title**: *On Convergence of a Truncation Scheme for Approximating Stationary Distributions of Continuous State Space Markov Chains and Processes*
- **Author(s)**: Alex Infanger, Peter W. Glynn
- **Copyright**: Copyright © 2022 Alex Infanger, Peter W. Glynn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.11738 (`arXiv:2206.11738`); arXiv math.PR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2206_11738` (re-exported via `Papers/arxiv_2206_11738.lean`) and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or megatheorems.

Every numbered theorem, assumption, key identity, and mathematical remark (Remarks 1–4) in the compiled paper (`FixedStateConvergencePaper.tex`, importing `FixedStateConvergence-input.tex`) is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`ProbabilityTheory.Kernel`, `TauCeti.Probability.markovChainLaw`, `ProbabilityTheory.IsSmallSetDoeblinMinorized`, `ProbabilityTheory.Kernel.IsHarrisRecurrent`, `ProbabilityTheory.weightedTVDist`). Remark 5 (`FixedStateConvergence-input.tex:283-285`) is an expository literature pointer to Orey (1971, p. 7).

- **Section 2 (Strong minorization, Assumptions A1–A2)**: Lyapunov hitting-time and return-time bounds (eqs. (2.1a)–(2.1b)), regenerative excursion representation and finite cycle $r$-reward bound (eqs. (2.2), (2.6)), Remarks 1–4 (countable irreducible case, Lebesgue-decomposition / density characterization of strong minorization, and $r$-regularity criteria), **Theorem 1** (`thm-1`), and **Theorem 2** (`thm::generalized-fixed-distribution-convergence`).
- **Section 3 ($m$-step minorization, Assumption A3)**: **Theorem 3** (`thm::m-step-minorization-convergence`) via an operator-renewal decomposition on an arbitrary measurable state space `[MeasurableSpace S]` (strictly generalizing the separable metric space hypothesis of Section 3; Remark 5 at `FixedStateConvergence-input.tex:283-285` is an expository citation to Orey 1971, p. 7).
- **Section 4 (Markov jump processes, Assumption A4)**: **Theorem 4** (`thm::Markov-jump-process-fixed-state-convergence`) requires a repair to literal Assumption A4: adding $\sup_{x \in C} r(x) < \infty$ (omitted from the literal statement at `FixedStateConvergence-input.tex:361-367`). Both a concrete counterexample on $\mathbb{R}$ refuting literal Theorem 4 (`Papers.arxiv_2206_11738.counterexample_literal_theorem_4`) and the proof of the amended Theorem 4 (`Papers.arxiv_2206_11738.theorem_4_markov_jump_process_convergence`) are formalized; see [Formalization Notes](#formalization-notes) for full details.

## Module Map

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2206_11738.lean` | Public umbrella re-exporting all submodules. |
| `Papers/arxiv_2206_11738/Defs.lean` | Hitting/return/exit times (`firstHitTime`, `firstReturnTime`, `exitTime`), `rewardSumUntil`, `IsTruncationSeq`, `truncAugKernel`, `killedKernel`, `splitSubKernel`, `truncSplitSubKernel`, Assumptions A1–A4 (`StrongMinorizationLyapunov`, `IsRRegular`, `MStepMinorizationLyapunov`, `IsJumpProcessStationary`, `IsNonExplosiveJump`, `JumpProcessLyapunovLiteral`, `JumpProcessLyapunov`), and ratio-representation weighted TV bounds (`weightedTVDist_ratio_add_le`, `tendsto_weightedTVDist_ratio_add`). |
| `Papers/arxiv_2206_11738/LyapunovHits.lean` | Monotone convergence of sub-Markov kernel powers, path-space hitting-time bridge, Lyapunov drift bounds (eqs. (2.1a)–(2.1b): `lintegral_rewardSumUntil_firstHitTime_le`, `lintegral_rewardSumUntil_firstReturnTime_le`), Remark 2 (`remark_2_minorization_iff_rnDeriv`, `remark_2_minorization_iff_exists_density`, `remark_2_minorization_of_density`), Remarks 3–4 (`isRRegular_dirac`, `isRRegular_of_lintegral_g_lt_top`), and almost-sure hitting of small sets. |
| `Papers/arxiv_2206_11738/ExcursionUniqueness.lean` | Regenerative excursion measure (`excursionMeasure`), eq. (2.6) (`excursionMeasure_C_eq_inv`, `invariant_excursionMeasure`), eq. (2.2) (`lintegral_excursionMeasure_le`), $\sigma$-finite invariant-measure uniqueness (`eq_smul_excursionMeasure_of_invariant`), Harris recurrence (`isHarrisRecurrent_of_excursion`), and dyadic resolvent uniqueness (`eq_of_invariant_of_mStepMinorized`). |
| `Papers/arxiv_2206_11738/StrongMinorization.lean` | Truncated excursion measures and mass balance (`truncExcursionMeasure`, `truncRegenProb`, `truncExitProb`), **Theorem 1** (`theorem_1_strong_minorization_phi_truncation`), **Theorem 2** (`theorem_2_generalized_fixed_distribution_convergence`), and **Remark 1** (`remark_1_countable_irreducible`). |
| `Papers/arxiv_2206_11738/MStepMinorization.lean` | Operator-renewal $m$-step decomposition (`mStepResidualOn`, `preHitOn`, `hitCOn`, `blockOccOn`, `cycleOccOn`, `cycleResOn`, `mStepExcursionOn`) and **Theorem 3** (`theorem_3_m_step_minorization_convergence`). |
| `Papers/arxiv_2206_11738/MarkovJumpProcess.lean` | Embedded-chain reduction, jump-process stationarity uniqueness (`eq_of_isJumpProcessStationary`), repaired **Theorem 4** (`theorem_4_markov_jump_process_convergence`), and the counterexample to literal Theorem 4 (`counterexample_literal_theorem_4`). |
| `Papers/arxiv_2206_11738/Witnesses.lean` | Joint non-vacuity witnesses (`witness_theorems_1_and_2` on $\mathbb{N}$, `witness_theorem_3` with $m = 2$ on $\mathbb{R}$, and `witness_theorem_4` with unbounded jump rate $\beta(x) = 1 + |x|$ on $\mathbb{R}$). |
| `## Formalization Notes` | Formalization notes documented for `arXiv:2206.11738`. |
