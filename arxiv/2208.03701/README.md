# Zero-Sum Continuous-Time Markov Games with One-Side Stopping (`arXiv:2208.03701`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yurii Averboukh, *Zero-sum continuous-time Markov games with one-side
stopping*, `arXiv:2208.03701`, arXiv math.OC (2022)
(`th39_markov_stopping_e.tex`).

## Formalization Notes

The notes below record mathematical statement and proof discrepancies identified in the compiled LaTeX
source `th39_markov_stopping_e.tex` (`arXiv:2208.03701`,
*Zero-sum continuous-time Markov games with one-side stopping*, by Yurii Averboukh) together with
how each item is resolved in the Lean 4 formalization.

---

### 1. Non-Càdlàg Indicator Stopping Rule $\hat{\vartheta}_\phi$ (Section 4, lines 161–168; Theorem 3.2)

- **Source location**: `th39_markov_stopping_e.tex`, Definition 2.2 (lines 64–66), Section 4
  (lines 161–171), and Theorem 3.2 (lines 144–147, using the definition of $\operatorname{Val}^+$
  in Section 3).
- **Note**: Definition 2.2 defines $\mathcal{T}_{\operatorname{fb}}$ as the
  set of càdlàg functions from $[0, T] \times \mathcal{S}$ to $\{0, 1\}$, and $\operatorname{Val}^+$
  is defined as an infimum over $(u, \vartheta) \in \mathcal{U}_{\operatorname{fb}} \times
  \mathcal{T}_{\operatorname{fb}}$. In Section 4 (lines 161–168), the candidate stopping rule
  $\hat{\vartheta}_\phi(t, i) = \mathbf{1}_{\{\phi(t, i) = g(t, i)\}}$ is stated to belong to
  $\mathcal{T}_{\operatorname{fb}}$. Even when $(Q, g, h)$ satisfies standing assumptions
  `(H1)`–`(H4)` and $\phi$ solves the Zachrisson equation with unilateral constraints, the
  indicator $\hat{\vartheta}_\phi(\cdot, i)$ need not be right-continuous at a contact point
  $t_* \in [0, T)$ where $\phi(t_*, i) = g(t_*, i)$ and $\phi(t, i) < g(t, i)$ immediately to
  the right, so $\hat{\vartheta}_\phi \notin \mathcal{T}_{\operatorname{fb}}$.
- **Compiling counterexample**: In `Papers/arxiv-2208.03701/Examples.lean`,
  `Papers.arxiv_2208_03701.not_isStoppingRule_naiveIndicator` constructs the two-state game on
  $[0, 1]$ with $Q = 0$, $h = 0$, and $g(t, i) = t(1 - t)$, proves that $\phi(t, i) = 0$ solves
  the Zachrisson equation (`zeroTrajectory_solvesZachrisson`), and proves
  `¬ IsStoppingRule BenchmarkState 1 (naiveIndicatorStoppingRule zeroTrajectory contactBarrierG 1)`
  because $\hat{\vartheta}_\phi(0, 0) = 1$ while $\hat{\vartheta}_\phi(t, 0) = 0$ for all
  $t \in (0, 1)$.
- **Resolution in Lean 4**:
  1. For Proposition 4.1 (`proposition_u_stable`), the contact hitting time
     $\hat{\tau}_{\phi, t_0}(\omega) = \inf(\{t \in [t_0, T]: \phi(t, \omega(t)) =
     g(t, \omega(t))\} \cup \{T\})$ (`contactStoppingTime`) is proved directly to be an
     $\mathbb{F}_{t_0}$-stopping time (`isHorizonStoppingTime_contactStoppingTime`) using
     continuity of $\phi, g$ and right-continuity of càdlàg paths.
  2. For Theorem 3.2 (`verification_theorem`), we define piecewise-constant càdlàg
     $\varepsilon$-suboptimal stopping rules $\vartheta_{\varphi, \varepsilon} \in
     \mathcal{T}_{\operatorname{fb}}$ (`epsSuboptimalStoppingRule`,
     `isStoppingRule_epsSuboptimalStoppingRule`) triggering on grid cells where
     $g - \varphi < \varepsilon / 2$, establish `proposition_u_stable_eps`
     ($\mathbb{E}^{\hat{u}_\varphi, \beta}_{t_0, i_0}[G^{\hat{u}_\varphi, \beta}_{t_0}(
     \bar{\tau}_{t_0}[\vartheta_{\varphi, \varepsilon}])] \le \varphi(t_0, i_0) + \varepsilon$),
     and let $\varepsilon \downarrow 0$ to obtain $\operatorname{Val}^+(t_0, i_0) \le
     \varphi(t_0, i_0)$.

---

### 2. Omitted Upper-Bound Hypothesis `(Z2)` in Proposition 4.1 (line 173)

- **Source location**: `th39_markov_stopping_e.tex`, Proposition 4.1 (lines 173–177).
- **Note**: Proposition 4.1 assumes only conditions `(Z1)` and `(Z3)` of Definition 3.1,
  omitting `(Z2)` ($\varphi(t, i) \le g(t, i)$ on $[0, T]$). Without `(Z2)`, the conclusion
  $\mathbb{E}^{\hat{u}_\varphi, \beta}_{t_0, i_0}[G^{\hat{u}_\varphi, \beta}_{t_0}(
  \hat{\tau}_{\varphi, t_0})] \le \varphi(t_0, i_0)$ does not hold in general: when
  $\varphi > g$ on $[t_0, T)$, condition `(Z3)` holds vacuously and contact is delayed until $t = T$,
  where $g(T, \cdot) = \varphi(T, \cdot)$ can strictly exceed $\varphi(t_0, i_0)$. (Line 173 also
  writes $\beta \in \mathcal{U}_{t_0}$ instead of $\beta \in \mathcal{V}_{t_0}$ for the second
  player's memory strategy.)
- **Compiling counterexample**: In `Papers/arxiv-2208.03701/Examples.lean`,
  `Papers.arxiv_2208_03701.proposition_u_stable_fails_without_Z2` considers the two-state game
  on $[0, 1]$ with $Q = 0$, $h = 0$, and $g(t, i) = 2t$ (`linearUpperGame_isMarkovGameData`),
  together with the smooth trajectory $\varphi(t, i) = 1 + t$ on $[0, 1]$ extended constantly
  outside $[0, 1]$ (`violatingTrajectory_ac_and_const`). This $\varphi$ satisfies `(Z1)`
  ($\varphi(1, i) = 2 = g(1, i)$) and `(Z3)` vacuously (`violatingTrajectory_satisfies_Z1_Z3`),
  yet at $(t_0, i_0) = (0, 0)$ we have $\hat{\tau}_{\varphi, 0} \equiv 1$ and expected payoff
  $2 > 1 = \varphi(0, 0)$.
- **Resolution in Lean 4**: `Papers.arxiv_2208_03701.proposition_u_stable` explicitly includes
  condition `(Z2)` (`hZ2 : ∀ t ∈ Set.Icc 0 T, ∀ i, φ t i ≤ g t i`) and $\beta \in \mathcal{V}_{t_0}$
  (`IsMemoryStrategy S V T t₀ β`).

---

### 3. Sign and Indexing Typographical Slips in Intermediate Proofs

- **Proof of Proposition 4.1 (`th39_markov_stopping_e.tex`, line 183)**: Writes
  $-H(t', \varphi(t', \omega(t')))$ instead of $-H_{\omega(t')}(t', \varphi(t'))$ (where
  $\varphi(t') = (\varphi(t', 1), \dots, \varphi(t', d))^T$).
- **Proof of Proposition 4.2 (`th39_markov_stopping_e.tex`, line 205)**: Writes
  $g(\tau, \omega(\tau)) - \int_{t_0}^\tau h(t', \omega(t'), \alpha(t', \omega),
  \tilde{v}_\varphi(t', \omega(t')))$ with a minus sign before the running-payoff integral
  instead of $+ \int_{t_0}^\tau h(\dots)\,dt'$.
- **Lemma 5.5 (line 317) and Proof of Lemma 5.4 (line 313)**: Lemma 5.5
  states $\varphi_N(r, i) - \varphi_N(s, i) \ge \int_s^r H_i(t, \varphi_N(t))\,dt - C_4/N$ without
  the minus sign before the integral (whereas its proof at lines 334–335 and Theorem 3.3 at line
  359 use $-\int_s^r H_i(t, \varphi_N(t))\,dt - C_4/N$), and Lemma 5.4 writes
  $-H_i(t_N^{k+1}, \psi_N^{k-1}(t_N^{k+1}))$ instead of $-H_i(t_N^{k+1}, \psi_N^k(t_N^{k+1}))$
  at $t = t_N^{k+1}$. All are formalized with the corrected signs and indices in
  `Papers/arxiv-2208.03701/Zachrisson.lean` (`approxSol_u_stability`, `approxSol_v_stability`).

## Source & Attribution

- **Title**: *Zero-sum continuous-time Markov games with one-side stopping*
- **Author(s)**: Yurii Averboukh
- **Copyright**: Copyright © 2022 Yurii Averboukh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.03701 (`arXiv:2208.03701v1`); arXiv math.OC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all definitions, lemmas, propositions, theorems, and corollaries of
`th39_markov_stopping_e.tex` (`arXiv:2208.03701`), proved completely
with zero `sorry`s and strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Path space, natural filtration, optional sampling, and strategies (`Section 2`)**:
   - The càdlàg path space `CadlagPath S T t₀` ($D([t_0, T], \mathcal{S})$) equipped with
     Billingsley's $J_1$ metric, Borel $\sigma$-algebra, equivalence with the cylindrical
     $\sigma$-algebra (`borel_eq_cylindrical`), path restriction `restrictPath`, natural filtration
     `pathFiltration`, and stopping times `IsHorizonStoppingTime`.
   - Continuous-time bounded right-continuous Optional Sampling Theorem
     (`integral_stoppedValue_eq_of_isRightContinuous_of_bdd`).
   - Feedback strategies (`IsFeedbackStrategy`), progressively measurable strategies with memory
     (`IsMemoryStrategy`, `memoryOfFeedback`), and càdlàg stopping rules (`IsStoppingRule`,
     `ruleStoppingTime`).
2. **Martingale problem, Poisson-uniformized path law, and game values (`Sections 2–3`)**:
   - The Dynkin compensated process `dynkinProcess`, generated probability predicate
     `IsGeneratedProbability`, and optional sampling identity `integral_dynkinProcess_stopped_eq`.
   - Explicit construction of generated probability measures `generatedProb` for feedback
     strategies via Poisson uniformization (`isGeneratedProbability_generatedProb`).
   - Cumulative payoff `gamePayoffProcess`, upper and lower game values `upperGameValue` and
     `lowerGameValue`, and the weak minimax inequality `lowerGameValue_le_upperGameValue`.
3. **Suboptimal strategies and verification (`Section 4`)**:
   - Measurable feedback selectors `firstSuboptimalStrategy` ($\hat{u}_\phi$) and
     `secondSuboptimalStrategy` ($\tilde{v}_\phi$) via Kuratowski–Ryll-Nardzewski selection,
     the contact stopping time `contactStoppingTime` ($\hat{\tau}_{\phi, t_0}$), and
     $\varepsilon$-suboptimal càdlàg stopping rules `epsSuboptimalStoppingRule`.
   - Verification inequalities `proposition_u_stable`, `proposition_u_stable_eps` (Proposition 4.1),
     and `proposition_v_suboptimal` (Proposition 4.2).
4. **Main verification, existence-uniqueness, and value theorems (`Sections 3 & 5`)**:
   - Backward Picard–Lindelöf grid approximations `approxOde` and `approxSol`, uniform bounds,
     Lipschitz equicontinuity, discrete stability estimates (Lemmas 5.1–5.5), and Arzelà–Ascoli
     convergence (`exists_solvesZachrisson`).
   - Theorem 3.2 (`verification_theorem`), Theorem 3.3 (`existsUnique_solvesZachrisson`), and
     Corollary 3.4 (`upperGameValue_eq_lowerGameValue`, `exists_gameValue`).

See `## Formalization Notes` for three minor source-text discrepancies identified
during formalization and verified with compiling counterexamples.

## Module Map

- `Papers/arxiv-2208.03701.lean` — Root module importing all formalization components.
- `Papers/arxiv-2208.03701/PathSpace.lean` — Càdlàg path space $D([t_0, T], \mathcal{S})$,
  Billingsley $J_1$ metric, cylindrical $\sigma$-algebra, natural filtration, Optional Sampling,
  feedback/memory strategies, and càdlàg stopping rules (Section 2).
- `Papers/arxiv-2208.03701/Zachrisson.lean` — Standing assumptions `(H1)`–`(H4)`, Zachrisson
  equation with unilateral constraints `(Z1)`–`(Z4)`, backward ODE approximations, Lemmas 5.1–5.5,
  and existence of solutions (Sections 3 & 5).
- `Papers/arxiv-2208.03701/JumpMeasure.lean` — Dynkin compensated process, generated probability
  martingale problem, and stopped-process expectation identity (Section 2 & Section 4).
- `Papers/arxiv-2208.03701/UniformizedChain.lean` — Ordered jump-simplex measures, piecewise-constant
  jump paths, and Peano–Baker transition semigroup agreement (Section 2).
- `Papers/arxiv-2208.03701/GeneratedProb.lean` — Uniformized path law `generatedProb` and proof
  that it solves the Dynkin martingale problem `isGeneratedProbability_generatedProb` (Section 2).
- `Papers/arxiv-2208.03701/GameValues.lean` — Cumulative payoff functional `gamePayoffProcess`,
  upper/lower values `upperGameValue` and `lowerGameValue`, and weak minimax inequality
  `lowerGameValue_le_upperGameValue` (Sections 2 & 3).
- `Papers/arxiv-2208.03701/SuboptimalStrategies.lean` — Measurable feedback selectors, contact
  stopping time, $\varepsilon$-suboptimal càdlàg stopping rules, and Propositions 4.1–4.2
  (Section 4).
- `Papers/arxiv-2208.03701/MainResults.lean` — Theorem 3.2 (`verification_theorem`), Theorem 3.3
  (`existsUnique_solvesZachrisson`), and Corollary 3.4 (`upperGameValue_eq_lowerGameValue`,
  `exists_gameValue`) (Section 3).
- `Papers/arxiv-2208.03701/Examples.lean` — Concrete two-state continuous-control benchmark game
  and compiling counterexamples for `## Formalization Notes`.
- `## Formalization Notes` — Source-text discrepancies and resolutions.

## Source Correspondence

| Source item (`th39_markov_stopping_e.tex`) | Lean declaration(s) in `Papers.arxiv_2208_03701` |
|:--- |:--- |
| Definition 2.1 | `IsFeedbackStrategy` |
| Definition 2.2 | `IsStoppingRule`, `ruleStoppingTime` |
| Definition 2.3 | `IsFeedbackStrategy` |
| Definition 2.4 | `IsMemoryStrategy`, `memoryOfFeedback` |
| Definition 2.5 | `dynkinProcess`, `IsGeneratedProbability`, `generatedProb`, `isGeneratedProbability_generatedProb` |
| Equation `(2)` | `lowerGameValue_le_upperGameValue` |
| Definition 3.1 | `zachrissonHamiltonian`, `SolvesZachrisson` |
| Theorem 3.2 | `verification_theorem` |
| Theorem 3.3 | `existsUnique_solvesZachrisson` (`exists_solvesZachrisson`, `unique_solvesZachrisson`) |
| Corollary 3.4 | `upperGameValue_eq_lowerGameValue`, `exists_gameValue` |
| Proposition 4.1 | `proposition_u_stable`, `proposition_u_stable_eps` |
| Proposition 4.2 | `proposition_v_suboptimal` |
| Lemma 5.1 | `approxSol_bound` |
| Lemma 5.2 | `approxOde_lipschitz` |
| Lemma 5.3 | `approxSol_lipschitz` |
| Lemma 5.4 | `approxSol_u_stability` |
| Lemma 5.5 | `approxSol_v_stability` |
