# `arxiv-2210.00520`: Periodic Orbits in Deterministic Discrete-Time Evolutionary Game Dynamics

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Sayak Bhattacharjee, Vikash Kumar Dubey, Archan Mukhopadhyay, and Sagar
Chakraborty, *"Periodic orbits in deterministic discrete-time evolutionary game dynamics: An
information-theoretic perspective"* (`arXiv:2210.00520v3`, Phys. Rev. E **107**, 064405, 2023).

All declarations live inside `namespace Papers.arxiv_2210_00520`, are built on canonical shared
carriers (`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`,
`InformationTheory.discreteKLDiv`, `InformationTheory.temperedSoftmax`,
`GameTheory.replicatorField`, `Dynamics.IsDiscreteLocallyAsymptoticallyStable`, `Matrix.mulVec`,
`Function.IsPeriodicPt`, `Function.minimalPeriod`, and `intervalIntegral`), and are verified under
standard Lean axioms.

## Source & Attribution

- **Title**: *Periodic orbits in deterministic discrete-time evolutionary game dynamics: An information-theoretic perspective*
- **Author(s)**: Sayak Bhattacharjee, Vikash Kumar Dubey, Archan Mukhopadhyay, Sagar Chakraborty
- **Copyright**: Copyright © 2022 Sayak Bhattacharjee, Vikash Kumar Dubey, Archan Mukhopadhyay, Sagar Chakraborty (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.00520 (`arXiv:2210.00520v3`); DOI: https://doi.org/10.1103/PhysRevE.107.064405; arXiv nlin.AO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- Every analytical definition, dynamical reduction, information-theoretic divergence bound,
  game-theoretic stability implication, and proposition in Sections II–III and Appendices A–D of
  `pre_resub2.tex` (`arXiv:2210.00520v3`) is formalized under
  standard Lean axioms.
- Section III.D (, Figs. 1–3) consists of numerical bifurcation
  diagrams and floating-point verification plots; its analytical definitions (`isoResidual`,
  `payoffMatrix2x2`, `logitIncentive`, `qReplicatorMap`) and qualitative claims (stable and
  unstable 2-period orbits, unidirectionality, and the Section IV Stag-Hunt fixed-point example)
  are formalized via exact rational matrix-game witnesses in `Examples.lean`.
- A minor sign-ordering discrepancy in the fixed-index-2 escort correction term of Appendices A
  and C is documented with explicit `q = 3` counterexamples and resolved via a sign-adapted
  correction term valid for all states and arbitrary finite strategy sets; see
  [Formalization Notes](#formalization-notes).

## Module Map

| Module | Contents |
| :--- | :--- |
| [`Papers/arxiv_2210_00520.lean`](Papers/arxiv_2210_00520/) | Umbrella module re-exporting all six submodules. |
| [`Defs.lean`](Papers/arxiv_2210_00520/Defs.lean) | Interior simplex distributions, matrix payoffs, discrete replicator / incentive / `q`-replicator / escort-incentive maps (Tables I–II), ESS / ISS / EISS, escort logarithm and divergence, discrete divergence differences, and correction terms. |
| [`OrbitDefs.lean`](Papers/arxiv_2210_00520/OrbitDefs.lean) | Heterogeneity factor, two-strategy scalar maps, local asymptotic stability, prime periodic orbits, Definitions 1a–1b (HO, HSO), Definitions 2a–2c (replicator, incentive, and escort-incentive ISO), and the ISO residual functional `isoResidual`. |
| [`FixedPoints.lean`](Papers/arxiv_2210_00520/FixedPoints.lean) | Map and criterion reductions, affine simplex preservation, continuous-time KL derivative under ISS, discrete-time KL Jensen lower bound (Eq. (6)) for arbitrary finite strategy sets, 1D contraction stability, and two-strategy local asymptotic stability $\implies$ EISS / ISS / ESS. |
| [`EscortDivergence.lean`](Papers/arxiv_2210_00520/EscortDivergence.lean) | Escort logarithm/divergence monotonicity, nonnegativity, and KL reduction; bilateral integral bounds (Eqs. (A1a)–(A1b)); single-step and multi-step escort divergence bounds (Appendices A and C) with `escortCorrection`; and exact `q = 3` counterexamples for the fixed-index-2 formula when $\hat{x}_1 < x_1$. |
| [`PeriodicOrbits.lean`](Papers/arxiv_2210_00520/PeriodicOrbits.lean) | HO periodicity characterization and `m = 1` Nash reduction; HSO telescoping identity, `m = 1` ESS reduction, stability $\implies$ HSO $\implies$ HO; ISO reductions and Appendix B double-Jensen bounds (Eq. (B1)); Proposition 1 (Section III.C, Eqs. (21)–(22)) and Proposition 2 (Appendix D, Eqs. (D1)–(D3)). |
| [`Examples.lean`](Papers/arxiv_2210_00520/Examples.lean) | General 1D linear instability (`|T'(xHat)| > 1`), global forward-invariance of the logit map, and exact rational witnesses for stable/unstable fixed points, stable 2-period orbit `{1/4, 3/4}`, unstable 2-period orbit `{1/5, 4/5}` (ISO but not HSO), and the Section IV Stag-Hunt fixed point `1/2` (not ESS/ISO). |

## Source-to-Lean Correspondence

| Paper Item (`pre_resub2.tex`) | Lean Declaration (`Papers.arxiv_2210_00520.*`) |
| :--- | :--- |
| Sec. II.A, Eqs. (2)–(4), Table I | `replicatorMap`, `incentiveMap`, `projectionIncentive`, `replicatorIncentive`, `logitIncentive`, `bestReplyIncentive`, `IsESS`, `IsISS`, `incentiveMap_replicatorIncentive`, `isISS_replicatorIncentive_iff_isESS` |
| Sec. II.A, continuous KL derivative | `hasDerivAt_discreteKLDiv_incentive`, `deriv_discreteKLDiv_incentive_neg_of_iss` |
| Sec. II.A, Eqs. (5)–(6a–c) | `klDivDiff_eq_neg_sum_log_ratio`, `klDivDiff_incentive_eq`, `klDivDiff_incentive_ge_neg_log`, `iss_ineq_of_klDivDiff_neg`, `ess_ineq_of_klDivDiff_replicator_neg` |
| Sec. II.B, Eqs. (7)–(9), Table II | `qReplicatorMap`, `escortIncentiveMap`, `escortIncentiveMap_id`, `escortIncentiveMap_qReplicator`, `qReplicatorMap_one`, `IsEISS`, `isEISS_id_iff_isISS` |
| Sec. II.A–B, 2-strategy stability $\implies$ ESS/ISS/EISS | `isLocallyAsymptoticallyStable_of_abs_deriv_lt_one`, `mul_sub_pos_of_isLocallyAsymptoticallyStable`, `isEISS_of_isLocallyAsymptoticallyStable_two`, `isISS_of_isLocallyAsymptoticallyStable_two`, `isESS_of_isLocallyAsymptoticallyStable_two` |
| Sec. II.B & App. A, Eqs. (10), (A1)–(A3) | `escortLog_id`, `escortDiv_nonneg`, `escortDiv_id_eq_discreteKLDiv`, `integral_escortLog_ge`, `integral_inv_escort_ge`, `escortDivDiff_escortIncentive_ge`, `escortDivDiff_escortIncentive_ge_literal`, `eiss_with_correction_of_escortDivDiff_neg`, `eiss_implies_corrected_eiss`, `counterexample_escortDivDiff_literal_single_step` |
| Sec. III.A, Defs. 1a–1b, Eqs. (11)–(13) | `IsHO`, `IsHSO`, `isHO_iff_periodicity_sum`, `isHO_orbit_iff_isPeriodicPt`, `isHO_one_iff_nash`, `hso_sum_eq_two_mul_diff`, `isHSO_one_iff_isESS`, `isHSO_of_isLocallyAsymptoticallyStable`, `isHO_of_isHSO` |
| Sec. III.B & App. B, Defs. 2a–2b, Eqs. (14)–(17), (B1) | `IsReplicatorISO`, `IsPeriodicReplicatorISO`, `IsIncentiveISO`, `isReplicatorISO_one_iff_isESS`, `isIncentiveISO_replicatorIncentive_iff`, `isIncentiveISO_one_iff_isISS`, `klDivDiffM_incentive_eq_sum`, `klDivDiffM_incentive_ge_inner_jensen`, `klDivDiffM_incentive_ge_outer_jensen`, `incentive_iso_ineq_of_klDivDiffM_neg`, `replicator_iso_ineq_of_klDivDiffM_neg` |
| Sec. III.B & App. C, Def. 2c, Eqs. (18)–(20), (C1)–(C2) | `IsEscortIncentiveISO`, `isEscortIncentiveISO_id_iff`, `isEscortIncentiveISO_one_iff_isEISS`, `escortDivDiffM_eq_sum`, `escortDivDiffM_escortIncentive_ge`, `iso_escort_with_correction_of_escortDivDiffM_neg`, `counterexample_escortDivDiffM_literal_two_step` |
| Sec. III.C, Proposition 1, Eqs. (21)–(22) | `two_period_orbit_interior`, `iso_two_sub_eq_hso_add_rhs`, `proposition1_stable_two_period_is_iso` |
| App. D, Proposition 2, Eqs. (D1)–(D3) | `appendixD_equiv_iso_two`, `proposition2_two_period_is_iso`, `proposition2_two_period_is_periodic_iso`, `proposition1_of_proposition2` |
| Sec. III.D & IV, Eqs. (23)–(24) & examples | `isoResidual_pos_iff`, `incentiveMap_logitIncentive`, `witness_stable_fixed_point_symGame`, `witness_stable_two_period_orbit`, `witness_unstable_fixed_point_is_ess`, `witness_unstable_two_period_orbit_is_iso_not_hso`, `witness_stag_hunt_unstable_fixed_point_not_ess` |

## Formalization Notes

This note documents a minor, locally repairable discrepancy identified in the compiled LaTeX
source `pre_resub2.tex` (`arXiv:2210.00520v3`) during
formalization.

### 1. Sign Condition for the Fixed-Index-2 Escort Correction Term (Appendices A and C)

- **Location**: `pre_resub2.tex:379-389` (Appendix A, Eqs. (A2d)–(A2e)
  and Eq. (A3), , , ) and
  `pre_resub2.tex:412-421` (Appendix C, Eqs. (C1c)–(C2),
  ).
- **Discrepancy**: In Appendix A, to pass from the integral representation Eq. (A2c) to Eq. (A2d)
  and isolate the nonnegative correction term
  $$C_\sigma(\hat{\mathbf{x}}, k) \coloneqq |\hat{x}_1 - x_1^{(k)}|(x_2^{(k)} - x_2^{(k+1)})\bigl[\sigma(x_2^{(k+1)})^{-1} - \sigma(x_2^{(k)})^{-1}\bigr]$$
  in Eq. (A3), the text fixes $\hat{x}_1 - x_1^{(k)} > 0$ "without any loss of generality" so that
  the negative prefactor $\hat{x}_i - x_i^{(k)} < 0$ occurs at index $i = 2$.
  - For a single step (Appendix A), fixing index $2$ in $C_\sigma$ is valid only when
    $\hat{x}_1 \ge x_1^{(k)}$ (for $\hat{x}_1 < x_1^{(k)}$, the negative prefactor occurs at
    index $i = 1$, where the upper integral bound requires index-$1$ escort values instead).
  - For a multi-step trajectory in Appendix C (Eqs. (C1c)–(C2)), summing the single-step bound
    over $j = k, \dots, k + m - 1$ with a fixed reference state $\hat{\mathbf{x}}^{(k)}$ prevents
    simultaneously assuming $\hat{x}_1^{(k)} \ge x_1^{(j)}$ at every step $j$ along an
    oscillating orbit.
- **Formalized counterexamples (standard Lean axioms)**: On the globally forward-invariant
  two-strategy $q = 3$ deformed replicator game with payoff matrix
  $\mathsf{\Pi} = \begin{bmatrix} 0 & 1 \\ 9 & 0 \end{bmatrix}$, interior fixed point
  $\hat{\mathbf{x}} = (1/10, 9/10)$, and initial state $\mathbf{x} = (1/5, 4/5)$ (so
  $\hat{x}_1 < x_1$), the literal fixed-index-2 lower bounds of Eqs. (A2e) and (C1c) strictly
  fail:
  - `Papers.arxiv_2210_00520.counterexample_escortDivDiff_literal_single_step`
  - `Papers.arxiv_2210_00520.counterexample_escortDivDiffM_literal_two_step`
- **Sharp repair**: Defining the sign-adapted nonnegative correction term for an arbitrary finite
  strategy set $\iota$ by
  $$\widetilde{C}_\sigma(\hat{\mathbf{x}}, \mathbf{x}, \mathbf{x}') \coloneqq \sum_{i \in \iota} \max(x_i - \hat{x}_i, 0)(x_i - x'_i)\bigl[\sigma(x'_i)^{-1} - \sigma(x_i)^{-1}\bigr]$$
  (`Papers.arxiv_2210_00520.escortCorrection`) recovers Eq. (A3) identically on two-strategy
  distributions whenever $\hat{x}_1 \ge x_1$ (`escortCorrection_eq_literal_of_ge`), remains
  nonnegative (`escortCorrection_nonneg`), and yields the unconditional single-step and
  multi-step escort divergence lower bounds and corrected EISS / ISO implications without any
  ordering restriction:
  - `Papers.arxiv_2210_00520.escortDivDiff_escortIncentive_ge`
  - `Papers.arxiv_2210_00520.escortDivDiff_escortIncentive_ge_literal` (retaining $\hat{x}_1 \ge x_1$)
  - `Papers.arxiv_2210_00520.eiss_with_correction_of_escortDivDiff_neg`
  - `Papers.arxiv_2210_00520.escortDivDiffM_escortIncentive_ge`
  - `Papers.arxiv_2210_00520.iso_escort_with_correction_of_escortDivDiffM_neg`
