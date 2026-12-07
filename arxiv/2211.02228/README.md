# Quantum Man-in-the-Middle Attacks: A Game-Theoretic Approach with Applications to Radars

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Yinan Hu and Quanyan Zhu**, *"Quantum Man-in-the-middle Attacks: a
Game-theoretic Approach with Applications to Radars"*, `arXiv:2211.02228v2` (2022).

## Formalization Notes

The notes below record minor statement discrepancies observed while formalizing the compiled source
`MAIN_ICASSP_PAPER.tex` of Yinan Hu and Quanyan Zhu, *Quantum Man-in-the-middle Attacks: a
Game-theoretic Approach with Applications to Radars* (`arXiv:2211.02228v2`), together with the
corresponding amended formulations proved under standard Lean axioms (and, where applicable,
compiling counterexamples or refutations in Lean: `2 × 2` strictly positive, simple-spectrum
density-matrix counterexamples for Item 1; a `2 × 2` strictly positive diagonal counterexample for
Item 2; and a general sequence-level refutation for Item 4; Item 3 is a proof-display slip
contradicted twelve lines later in the source proof itself).

### 1. Kraus Adjoint Order and Operator Class in Equation (5), Lemma 1, Claim 1, and Claim 2

- **Source location**: `MAIN_ICASSP_PAPER.tex` (`arXiv:2211.02228v2`), Section 2.1 (Notations,
  line 197; Equation (5), line 245; Lemma 1, lines 253–257) and Appendix 5.1 (Claim 1 and
  Equation (14), lines 413–419; Claim 2 and Equation (18), lines 449–455).
- **Observation**: Equation (5) writes the operator-sum normalization constraint as
  $\sum_k E_k^l E_k^{l\dagger} = \mathbf{1}$ (unitality), whereas line 464 in the proof of Claim 2
  writes and uses the standard trace-preservation condition
  $\sum_{k=1}^{d^2} E_k^{1\dagger} E_k^1 = \mathbf{1}$ (matching Nielsen and Chuang [11]). In
  addition, line 197 introduces $B(\mathcal{H})$ in prose as positive Hermitian bounded operators,
  whereas line 431 constructs Kraus operators as off-diagonal elementary matrices.
  - Under $\sum_k E_k E_k^\dagger = \mathbf{1}$ alone (`IsUnitalKrausFamily`), Claim 2 does not
    hold: the channel output need not have unit trace (`exists_unitalKrausFamily_not_isDensityMatrix`),
    and a unital Kraus map cannot increase the largest eigenvalue of $\rho_1$
    (`exists_unitalKrausFamily_no_solution`).
  - Under Hermitian Kraus operators (`(E k).IsHermitian`) satisfying $\sum_k E_k^\dagger E_k = \mathbf{1}$,
    every resulting channel is doubly stochastic (unital and trace-preserving) and cannot map
    $\rho_1 = \mathrm{diag}(2/3, 1/3)$ to $\rho'_1 = \mathrm{diag}(5/6, 1/6)$
    (`exists_hermitian_kraus_no_solution`).
- **Counterexamples in Lean**:
  - `Papers.arxiv_2211_02228.exists_unitalKrausFamily_not_isDensityMatrix`
  - `Papers.arxiv_2211_02228.exists_unitalKrausFamily_no_solution`
  - `Papers.arxiv_2211_02228.exists_hermitian_kraus_no_solution`
  (all in `Papers/arxiv_2211_02228/KrausEquivalence.lean`).
- **Amended statements in Lean**: Using general `n × n` matrices satisfying the trace-preserving
  Kraus completeness relation $\sum_k E_k^\dagger E_k = \mathbf{1}$ (`IsKrausFamily` /
  `IsAttackerKrausPair`), Claim 2 (`isDensityMatrix_krausChannel_of_isKrausFamily`), Claim 1
  (`exists_isKrausFamily_krausChannel_eq`, via an explicit $d^2$-element spectral replacement
  family `replacementKrausFamily` avoiding division by off-diagonal entries of $\rho_1$), and
  Lemma 1 (`exists_isAttackerKrausPair_eq` and `attackerActionImage_eq_densityPairs`) hold for all
  density matrices $\rho_1, \rho_0, \rho'_1, \rho'_0$.

### 2. Prior-Odds Threshold Convention in Equations (3) and (4)

- **Source location**: `MAIN_ICASSP_PAPER.tex` (`arXiv:2211.02228v2`), Section 2, Equations (3)
  (lines 217–222) and (4) (lines 234–241).
- **Observation**: Line 217 defines $\tau = c_1 / c_0$ and sets $\Pi^*_1(\tau)$ in (3) to be the
  projection onto the positive eigenspace of $\rho_1 - \tau \rho_0$, while lines 237–241 state that
  minimizing the Bayesian risk
  $u_B(\Pi_1, \rho_1, \rho_0) = c_1 \mathrm{Tr}((\mathbf{1} - \Pi_1)\rho_1) + c_0 \mathrm{Tr}(\Pi_1 \rho_0)$
  yields $\Pi^*_1(\tau)$. Since $\mathrm{Tr}(\rho_1) = 1$,
  $$u_B(\Pi_1, \rho_1, \rho_0) = c_1 - \mathrm{Tr}\bigl(\Pi_1 (c_1 \rho_1 - c_0 \rho_0)\bigr)
    = c_1 - c_1 \mathrm{Tr}\!\left(\Pi_1 \left(\rho_1 - \frac{c_0}{c_1}\rho_0\right)\right),$$
  so the Bayesian-optimal Helstrom threshold is $\tau = c_0 / c_1$ (prior odds of $H_0$ to $H_1$,
  Helstrom [7]), which agrees with $c_1 / c_0$ precisely for equal priors $c_1 = c_0 = 1/2$
  ($\tau = 1$, as in Section 3). Note that Proposition 1 optimizes $u_A(\rho'_1, \rho'_0, \Pi^*_1)$
  for any fixed Hermitian measurement $\Pi^*_1$, and Proposition 2 quantifies over all projective
  measurements $\Pi^*_1 \in \mathcal{V}$, so neither downstream proposition is affected by the
  choice of $\tau$.
- **Counterexample in Lean**: `Papers.arxiv_2211_02228.exists_counterexample_inverted_prior_odds`
  (`Papers/arxiv_2211_02228/Defs.lean`), exhibiting positive-definite `2 × 2` real diagonal density
  matrices $\rho_1 = \mathrm{diag}(3/5, 2/5)$, $\rho_0 = \mathrm{diag}(2/5, 3/5)$ and priors
  $c_1 = 3/4, c_0 = 1/4$ where $\tau = c_0 / c_1 = 1/3$ achieves risk $1/4$ whereas
  $\tau = c_1 / c_0 = 3$ yields risk $3/4$.
- **Amended statement in Lean**: `Papers.arxiv_2211_02228.detectorBayesRisk_helstromProjection_le`
  and `Papers.arxiv_2211_02228.QuantumMITMStackelbergGame.detectorObjective_optimalMeasurement_le`
  (`Papers/arxiv_2211_02228/Defs.lean`), proving Helstrom optimality at $\tau = c_0 / c_1$ over all
  POVM effects (and hence all orthogonal projections).

### 3. Trace Normalization Typo in Appendix 5.2

- **Source location**: `MAIN_ICASSP_PAPER.tex` (`arXiv:2211.02228v2`), Appendix 5.2 (Proof of
  Proposition 1, lines 523 and 535).
- **Observation**: Line 523 displays the equality constraint $\mathrm{Tr}(\rho'_0) = 0$ alongside
  $\mathrm{Tr}(\rho'_1) = 1$. This is a minor typographical slip for the density-operator
  unit-trace normalization $\mathrm{Tr}(\rho'_0) = 1$, which line 535 immediately uses to conclude
  $Z_0 = 1$ (matching `optimalAttackerDensity0_eq` in `Papers/arxiv_2211_02228/Defs.lean`, as well
  as `QuantumMITMStackelbergGame.optimalLeaderDensity0_eq` and
  `QuantumMITMStackelbergGame.isDensityMatrix_optimalLeaderDensity0` in
  `Papers/arxiv_2211_02228/OptimalStrategies.lean`, showing $\rho'^*_0 = \rho_0$ with unit trace
  `1`).

### 4. Index-Order Convention and Perturbative Hypotheses in Appendix 5.3 (Proposition 2)

- **Source location**: `MAIN_ICASSP_PAPER.tex` (`arXiv:2211.02228v2`), Section 2.1 (Proposition 2,
  Equation (12), lines 342–350) and Appendix 5.3 (Assumption 1 and Proof of Proposition 2, lines
  541–636).
- **Observation**: Assumption 1 (line 546) states simultaneously that the eigenvalues $\eta_j$ of
  $\rho_1 - \tau\rho_0$ are arranged in descending order and are positive for $j \ge k_0$
  (`strictAnti_pos_suffix_impossible` in `Papers/arxiv_2211_02228/DetectionLimitsAndRadar.lean`
  formally proves under standard Lean axioms that no strictly descending sequence `StrictAnti η` on
  `Fin d` can satisfy `0 < η j ↔ k₀ ≤ j.val` when `0 < k₀ < d`); in descending order, the positive
  eigenvalues occupy the initial segment $j < k_0$ (formalized in 0-indexed `Fin d` as `j.val < k₀`
  in `IsPerturbationRegime`). Moreover, while Appendix 5.3 derives Equation (12) via first-order
  Rayleigh–Schrödinger perturbation expansions in $1/\lambda$ under simple-spectrum and
  spectral-gap hypotheses, the two-sided inequality
  $P_D(\Pi^*_1) e^{-1/\lambda} \le \bar{P}_D(\Pi^*_1) \le P_D(\Pi^*_1)$ is exact and holds
  unconditionally for every positive-definite density matrix $\rho_1$, every $\lambda > 0$, and
  every POVM effect $P$ (in particular every orthogonal projection), as proved in
  `fundamental_limit_detection_rate_of_isEffect` and `fundamental_limit_detection_rate`
  (`Papers/arxiv_2211_02228/DetectionLimitsAndRadar.lean`).

## Source & Attribution

- **Title**: *Quantum Man-in-the-middle Attacks: a Game-theoretic Approach with Applications to Radars*
- **Author(s)**: Yinan Hu, Quanyan Zhu
- **Copyright**: Copyright © 2022 Yinan Hu, Quanyan Zhu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02228 (`arXiv:2211.02228v2`); arXiv eess.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All definitions, lemmas, claims, propositions, analytical remarks, and the three-mode photonic
quantum radar case study in `arXiv:2211.02228v2` are formalized inside
`namespace Papers.arxiv_2211_02228` and proved **under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero external megatheorems and zero unproved
hypotheses. All matrix-analytic results are stated polymorphically over `{𝕜 : Type*} [RCLike 𝕜]`,
covering both real Hilbert spaces (`𝕜 = ℝ`, Section 1 notation) and complex quantum state spaces
(`𝕜 = ℂ`). Section 3's quantum radar benchmark is formalized both on the non-orthogonal
coherent-state overlap model (`CoherentGeometry.lean`, `CoherentRadar.lean`, realizing exact
Gaussian overlaps `⟪vᵢ, vⱼ⟫ = exp(-|αᵢ - αⱼ|² / 2)` for `N_B = 0.4, x = 0.9, c₀ = c₁ = 0.5`,
proving non-commutativity `ρ₁ ρ₀ ≠ ρ₀ ρ₁` and `ρ₁ Π₁* ≠ Π₁* ρ₁`, strict separation
`0 < P_F < P_D < 1`, strict degradation `P_D exp(-lam⁻¹) ≤ P̄_D < P_D`, full Kraus Stackelberg
equilibrium, and high-separation convergence `R → +∞` to the orthonormal limit) and on the exact
three-mode orthonormal Fock limit (`DetectionLimitsAndRadar.lean`, giving closed-form rates, strict
monotonicity in `lam`, and noise-coincident Bayesian risk comparisons). Minor statement
discrepancies in Equation (5), line 217, line 523, and line 546 are documented with adjusted
formulations (and compiling counterexamples or refutations where applicable) in
`## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2211_02228/Defs.lean` | Spectral density ensembles (`ketBra`, `spectralDensity` over `PaperLib`'s `Matrix.ketBra`) and equivalence with `Matrix.IsDensityMatrix`; pure-state `decisionRule`, `detectionRate`, `falseAlarmRate`, and `detectorBayesRisk`; Helstrom spectral projection `helstromProjection`, ket-bra eigenbasis expansion, optimality at `τ = c₀ / c₁` (`detectorBayesRisk_helstromProjection_le`), and inverted-threshold counterexample (`exists_counterexample_inverted_prior_odds`); Kraus families (`IsKrausFamily`, `IsAttackerKrausPair`, `IsUnitalKrausFamily`), attacker objectives (`attackerCostEReal`, `attackerCost`), optimal state formulas (`optimalPartitionFunction`, `optimalAttackerDensity0`, `optimalAttackerDensity1`), genuine rates, and `QuantumMITMStackelbergGame`. |
| `Papers/arxiv_2211_02228/KrausEquivalence.lean` | Appendix 5.1 Claim 2 (`isDensityMatrix_krausChannel_of_isKrausFamily`), Claim 1 (`replacementKrausFamily`, `exists_isKrausFamily_krausChannel_eq`), Lemma 1 (`exists_isAttackerKrausPair_eq`, `attackerActionImage_eq_densityPairs`), and `2 × 2` counterexamples for unital and Hermitian Kraus variants (`exists_unitalKrausFamily_not_isDensityMatrix`, `exists_unitalKrausFamily_no_solution`, `exists_hermitian_kraus_no_solution`). |
| `Papers/arxiv_2211_02228/OptimalStrategies.lean` | Effective Hamiltonian `attackerHamiltonian` and bridge to `Matrix.gibbsDensity`; Proposition 1 global optimality and strict uniqueness in both `EReal` (`attackerCostEReal_optimal_le`, `attackerCostEReal_eq_optimal_iff`) and `ℝ` (`attackerCost_optimal_le`, `attackerCost_eq_optimal_iff`); asymptotic limits as `lam → +∞` (`tendsto_optimalAttackerDensity1_atTop`, `tendsto_genuineDetectionRate_atTop`) and `lam → 0⁺` (`tendsto_genuineDetectionRate_nhdsWithin_zero`); commuting classical reduction (`commute_helstromProjection_of_commute`, `optimalAttackerDensity1_of_commute`, `genuineDetectionRate_of_commute`). |
| `Papers/arxiv_2211_02228/DetectionLimitsAndRadar.lean` | Exact spectral-Hessian differential inequality `re_trace_mul_exp_sub_smul_ge` and unconditional Proposition 2 bounds `P_D(P) exp (-lam⁻¹) ≤ P̄_D(P) ≤ P_D(P)` (`fundamental_limit_detection_rate_of_isEffect`, `fundamental_limit_detection_rate`); Appendix 5.3 perturbation regime `IsPerturbationRegime`, descending-order impossibility (`strictAnti_pos_suffix_impossible`), non-commuting rational witness (`exists_noncommuting_isPerturbationRegime`), and tightness (`exists_genuineDetectionRate_lt_mul_exp_add`); end-to-end Kraus Stackelberg equilibrium (`QuantumMITMStackelbergGame.exists_kraus_stackelberg_equilibrium`); Section 3 orthonormal three-mode Fock limit (`radarDensityH0`, `radarDensityH1`), `Fin 3` exact Helstrom projection and genuine detection rate (`genuineDetectionRate_radar_fin3`), strict monotonicity in `lam` (`genuineDetectionRate_radar_strictMono_lam`), noise-coincident comparison (`detectorBayesRisk_radar_coincident_gt`), and `quantumRadarBenchmarkGame`. |
| `Papers/arxiv_2211_02228/CoherentGeometry.lean` | Arbitrary-state quantum radar ensembles (`radarStateH0`, `radarStateH1`, `posDef_radarStateH1`); Gaussian coherent-state overlap `coherentOverlap`, three-point Gram determinant positivity `coherentGramDet_pos`, and explicit isometric `Fin 3` mode vectors (`coherentMode0`, `coherentMode1`, `coherentMode2`) with trivial common orthogonal complement (`coherentModes_span`). |
| `Papers/arxiv_2211_02228/CoherentRadar.lean` | Non-orthogonal coherent-state quantum radar densities (`coherentRadarH0`, `coherentRadarH1`), genuine non-commutativity (`not_commute_coherentRadarH1_H0`, `not_commute_coherentRadarH1_helstromProjection`), strict counterfactual rate separation (`0 < P_F < P_D < 1`), strict attacker degradation (`genuineDetectionRate_lt_detectionRate_coherentRadar`), Section 3 benchmark `coherentRadarBenchmarkGame` with full Kraus Stackelberg equilibrium (`exists_kraus_equilibrium_coherentRadarBenchmarkGame`), and high-separation convergence (`tendsto_coherentRadarH0_atTop`, `tendsto_coherentRadarH1_atTop`) to the orthonormal Fock limit. |
