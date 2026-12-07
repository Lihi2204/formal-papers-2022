# Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with Imperfect Phase Compensation (`arXiv:2201.02129v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the system model, asymptotic phase-error analysis, power-allocation bounds, global optimality results, and adaptive user pairing algorithms from Kusuma Priya P., Pavan Reddy M., and Abhinav Kumar, *"Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with Imperfect Phase Compensation"* (`arXiv:2201.02129v1`, `main.tex`).

## Formalization Notes

All items below concern compiled statements and proofs in `main.tex` (`arXiv:2201.02129v1`) under the paper's standing hypotheses `0 < γ₂^CSI < γ₁^CSI`, `δ ∈ [0, π)`, and OMA rate targets `R̄ᵢ = Rᵢ^OMA`. Compiling counterexamples and adjusted formulations are formalized in [`Papers/arxiv_2201_02129/Errata.lean`](Papers/arxiv_2201_02129/Errata.lean) under standard Lean axioms.

### 1. EEPA User-Pairing Threshold Existence and Equivalence (Section III-B.1, Eqs. (39)–(40))

- **Compiled statement**: Setting `α₂ = 1` in the strong-user rate constraint (Eq. (28)) gives `α₁ ≥ κ + η = ((2^{R̄₁} - 1) / γ₁^CSI) [γ₂^CSI + 1 / sinc²(δ)]` (Eq. (39)), from which the two unnumbered displays between Eq. (39) and Eq. (40) define `sinc²(δ_{UB₁}) = 1 / (γ₁^CSI / (2^{R̄₁} - 1) - γ₂^CSI)` and `sinc²(δ_{UB₂}) = (2^{R̄₂} - 1) / γ₂^CSI`, and Eq. (40) together with the following sentence states that users are paired in NOMA if and only if `δ ≤ min{δ_{UB₁}, δ_{UB₂}}`.
- **Note**: Whenever `γ₁^CSI / (2^{R̄₁} - 1) ≤ γ₂^CSI`, the denominator of the first unnumbered display between Eq. (39) and Eq. (40) is non-positive, so no real `δ_{UB₁}` solves that equation (because `sinc²(x) ≥ 0` for all `x ∈ ℝ`). Nevertheless, feasible NOMA power allocations with `α₂ < 1` can still exist.
- **Counterexample (`erratum_eepa_criterion_counterexample`)**: For `γ₁^CSI = 10`, `γ₂^CSI = 5`, `δ = 0`, and `R̄ᵢ = Rᵢ^OMA`, we have `2^{R̄₁} - 1 = √11 - 1`, so `γ₁^CSI / (2^{R̄₁} - 1) - γ₂^CSI = √11 - 4 < 0`; hence no real `δ_{UB₁}` exists, yet `(α₁, α₂) = (1, α₂^MPA)` is a feasible NOMA power allocation.
- **Adjusted formulation (`isFeasiblePowerAlloc_nonempty_iff`, `pairDecisionEEPAExact`)**: Under `0 < γ₁^CSI`, `0 < γ₂^CSI`, `0 < sinc²(δ)`, `0 < R̄₁`, and `0 ≤ R̄₂`, the feasible power allocation set is nonempty if and only if `α₂^lb ≤ min{α₂^ub, 1}`.

### 2. Uncapped KKT Expression in the Proof of Lemma 1 (Section III-A, Proof of Lemma 1)

- **Compiled statement**: Eq. (24) defines `α₂^MPA = min{α₂^ub, 1}`, whereas the KKT case analysis in the proof of Lemma 1 concludes `(α₁, α₂) = (1, α₂^ub)` without repeating the `min{α₂^ub, 1}` cap.
- **Note**: When `α₂^ub > 1`, the uncapped pair `(1, α₂^ub)` violates the transmit-power upper bound `α₂ ≤ 1` (Eq. (17)), while the capped pair `(1, min{α₂^ub, 1}) = (1, 1)` of Eq. (24) is feasible and uniquely optimal.
- **Counterexample (`erratum_lemma1_uncapped_counterexample`)**: For `γ₁^CSI = 10`, `γ₂^CSI = 1`, `δ = 0`, and `R̄ᵢ = Rᵢ^OMA`, we have `α₂^ub = (11 - √11) / (√11 - 1) > 1`, so `(1, α₂^ub)` is infeasible, whereas `(1, 1)` is feasible and uniquely maximizes `ASR`.
- **Adjusted formulation (`lemma1_mpa_optimal`)**: Proven directly for the capped allocation `(alpha1MPA, alpha2MPA) = (1, min{α₂^ub, 1})` across both `α₂^ub ≤ 1` and `1 < α₂^ub`.

### 3. Odd-`G` Loop Guard in Algorithm 1 (Algorithm 1)

- **Compiled statement**: With 1-based user index `i ∈ [1, G]`, Algorithm 1 loops `while i < G / 2 + 1` and pairs user `i` with user `G - i + 1`.
- **Note**: When `G` is odd, `i = (G + 1) / 2` satisfies `i < G / 2 + 1` and pairs user `(G + 1) / 2` with itself (`G - i + 1 = i`).
- **Counterexample (`erratum_alg1_odd_users_self_pair`)**: At `G = 3` and `i = 2`, `2 < 3 / 2 + 1` holds and `G - i + 1 = 2`.
- **Adjusted formulation (`alg1_distinct_pairing_bounds`, `aupUserMode`)**: Distinct-user pairing (`i < G - i + 1`) holds if and only if `i < (G + 1) / 2` in 1-based indexing (`j < G / 2` in 0-based indexing `j ∈ {0, …, G - 1}`), leaving the median user `j = G / 2` in OMA when `G` is odd.

### 4. USPA Array Response Phase-Exponent Notation (Section II)

- **Compiled statement**: The display formula for the USPA array response vector `a_X(ω^a, ω^e)` prints `x sin(ω^a) sin(ω^a) + y cos(ω^e)` in the exponent instead of `x sin(ω^a) sin(ω^e) + y cos(ω^e)`.
- **Formalization note (`uspaArrayResponse`, `normSq_uspaArrayResponse`)**: Because every entry `exp(j φ(x, y))` has unit modulus for any real phase table `φ : Fin m × Fin m → ℝ`, the squared norm identity `‖a_X(ω^a, ω^e)‖² = X` used in Eq. (7) holds identically without modification.

## Source & Attribution

- **Title**: *Spectral and Energy Efficient User Pairing for RIS-assisted Uplink NOMA Systems with Imperfect Phase Compensation*
- **Author(s)**: Kusuma Priya P., Pavan Reddy M., Abhinav Kumar
- **Copyright**: Copyright © 2022 Kusuma Priya P., Pavan Reddy M., Abhinav Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02129 (`arXiv:2201.02129v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions, probabilistic limits, power-allocation bounds, optimality theorems, adaptive user pairing guarantees, and formalization notes counterexamples/repairs are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Section IV presents empirical Monte Carlo simulation plots for a Poisson point process cellular deployment rather than mathematical theorems; the analytical parameter configurations (`[8, 5]` dB and `[8, 2]` dB) used in Section IV are instantiated in `MPA.lean` and `Errata.lean`.

## Module Map

- [`Papers/arxiv_2201_02129.lean`](Papers/arxiv_2201_02129/): Umbrella module re-exporting all formalization modules.
- [`Papers/arxiv_2201_02129/SystemModel.lean`](Papers/arxiv_2201_02129/SystemModel.lean) (Section II):
  - Uniform square planar array (USPA) response vectors (`uspaArrayResponse`) and squared-norm identity (`normSq_uspaArrayResponse`).
  - Phase-compensated RIS reflection matrices (`risReflectionMatrix`), user–RIS–BS channel factorization (`risChannel_mulVec`), and cascaded channel squared norm (`normSq_risChannel_mulVec`, `normSq_risChannel_mulVec_uspa`).
  - Strong law of large numbers (`phaseErrorAvg_tendsto_sinc_sq`) and exact uniform phase-error expectation (`integral_cexp_uniformMeasure_eq_sinc`) converging to `Real.sinc δ ^ 2`.
  - Effective user CSI (`channelStateInfo`), OMA/NOMA SINRs (`sinrOMA`, `sinrNOMA1`, `sinrNOMA2`), achievable data rates (`rateOMA`, `rateNOMA1`, `rateNOMA2`), achievable sum rate (`asrNOMA`), energy efficiency (`eeNOMA`), sum-rate simplification identity (`asrNOMA_eq_logb`), and monotonicity lemmas.
- [`Papers/arxiv_2201_02129/MPA.lean`](Papers/arxiv_2201_02129/MPA.lean) (Section III-A):
  - Feasible uplink NOMA power allocation predicate (`IsFeasiblePowerAlloc`) and linearized polytope characterization (`isFeasiblePowerAlloc_iff_bounds`).
  - Weak-user power bounds (`alpha2LB`, `alpha2UB`), pairing threshold (`mpaThresholdRHS`), and maximum tolerable phase error (`mpaDeltaUB`, `delta_le_mpaDeltaUB_iff`).
  - **Lemma 1** (`lemma1_mpa_optimal`, `lemma1_mpa_optimal_oma`): feasibility, global optimality (`IsMaxOn`), and strict uniqueness of `(1, min{α₂^ub, 1})` for sum-rate maximization, together with the `[8, 5]` dB witness (`mpa_eight_five_zero_witness`).
- [`Papers/arxiv_2201_02129/EEPA.lean`](Papers/arxiv_2201_02129/EEPA.lean) (Section III-B):
  - Worst-case strong-user power bound (`alpha1WorstCaseLB`), pairing thresholds (`eepaThreshold1RHS`, `eepaThreshold2RHS`), and phase-error bound `δ_ub^EEPA = min{δ_ub,1, δ_ub,2}` (`eepaDeltaUB`, `delta_le_eepaDeltaUB_iff`).
  - Directional strict pseudoconcavity (`eeNOMA_strictPseudoconcave`) and strict quasiconcavity (`strictQuasiconcaveOn_eeNOMA`, `strictQuasiconcaveOn_eeNOMA_feasible`) of energy efficiency.
  - Compactness and convexity of the feasible set (`isCompact_feasibleSet`, `convex_feasibleSet`), existence and uniqueness of the EEPA maximizer (`existsUnique_isMaxOn_eeNOMA`, `alpha1EEPA`, `alpha2EEPA`, `eepa_strict_unique`), upper-right boundary characterization (`eepa_on_upper_right_boundary`), and Dinkelbach fractional-programming equivalence (`dinkelbach_optimal_iff`, `dinkelbach_step_monotone`).
- [`Papers/arxiv_2201_02129/AdaptiveUserPairing.lean`](Papers/arxiv_2201_02129/AdaptiveUserPairing.lean) (Algorithm 1):
  - Descending-CSI user sorting (`sortUsersByCSI`), MPA and EEPA pair decision rules (`pairDecisionMPA`, `pairDecisionEEPA`, `pairDecisionEEPAExact`), and full `G`-user adaptive user pairing (`aupUserMode`, `aupUserRate`, `aupTotalSumRate`).
  - Individual OMA rate guarantees (`aupUserRate_ge_rateOMA_mpa`, `aupUserRate_ge_rateOMA_eepa`, `aupUserRate_ge_rateOMA_eepaExact`), total sum-rate dominance (`aupTotalSumRate_ge_oma_mpa`, `aupTotalSumRate_ge_oma_eepa`), and per-pair NOMA optimality (`aup_pair_optimal_mpa`, `aup_pair_optimal_eepa`).
- [`Papers/arxiv_2201_02129/Errata.lean`](Papers/arxiv_2201_02129/Errata.lean) & `## Formalization Notes`:
  - Formal counterexamples and adjusted formulations for source discrepancies in `arXiv:2201.02129v1`.
