# Optimal quantum dataset for learning a unitary transformation (`arXiv:2203.00546`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Zhan Yu, Xuanqiang Zhao, Benchi Zhao, and Xin Wang,
*Optimal quantum dataset for learning a unitary transformation* (`arXiv:2203.00546`).
All declarations live in `namespace Papers.arxiv_2203_00546` and are proved unconditionally
under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimal quantum dataset for learning a unitary transformation*
- **Author(s)**: Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin Wang
- **Copyright**: Copyright © 2022 Zhan Yu, Xuanqiang Zhao, Benchi Zhao, Xin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00546 (`arXiv:2203.00546v3`); DOI: https://doi.org/10.1103/PhysRevApplied.19.034017
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, equations, propositions, lemmas, corollaries,
and remarks from `main.tex`, together with the unitarity of the
Section III.B quantum oracles and explicit joint non-vacuity and optimality witnesses:

- **Section II.A (Setting & Quantum Risk)**: `n`-qubit Hilbert space `EuclideanSpace ℂ (QubitBasis n)`,
  squared trace-distance loss `L_U(V; ρ) = T(U ρ U†, V ρ V†)²`, empirical risk, perfect training,
  Haar-averaged quantum risk `R_U(V)`, complex 2-design integral formula, closed-form Eqs. (5)–(6)
  `R_U(V) = 1 - (2^n + |Tr(U† V)|²) / (2^n (2^n + 1))`, and Remark 1 equivalence between unitary
  learning and unitary distinguishing up to global phase.
- **Section II.B & Appendix (Pure-State Datasets)**: Appendix Lemma S1 (worst-case orthonormal basis
  risk), Proposition 1 (upper bound `1 - (2^n + (2t - 2^n)²) / (2^n (2^n + 1))` for `t` linearly
  independent pure states with `2^{n-1} ≤ t ≤ 2^n`), Appendix Corollary S1 (sufficiency of `2^n`
  linearly independent pure states, including a non-orthogonal witness), and the optimality lower
  bound proving that fewer than `2^n` pure states cannot form a sufficient dataset (`t_min = 2^n`).
- **Section II.C & Appendix (Linear-Size Mixed Dataset `𝒟₁`)**: explicit `(n + 1)`-state dataset
  `𝒟₁ = {ρ₀, ρ₁, …, ρ_n}` built from tensor products of `|+⟩⟨+|`, `|0⟩⟨0|`, and `I/2`, Appendix
  Lemmas S2 and S3, and Proposition 2 proving sufficiency of `𝒟₁`.
- **Section II.D & Appendix (Optimal Two-State Mixed Datasets `𝒟₂`)**: Appendix Lemma S4 (worst-case
  risk `1 - 1 / (2^n + 1)` for any single mixed state, so `t_min ≥ 2`), Proposition 3 (sufficiency
  of two full-rank mixed states with nondegenerate eigenvalues and mutually nonorthogonal
  eigenvectors), an explicit deterministic DFT witness establishing joint non-vacuity and `t_min = 2`,
  and Appendix Corollary S2 (Hilbert–Schmidt random mixed states via Życzkowski–Sommers complex
  Ginibre Wishart equivalence, proving almost-sure sufficiency and `𝔼_U[𝔼_𝒟[R_U(V)]] = 0` under
  normalized Haar measure `TauCeti.haarProb`).
- **Section III.B (Oracle Compiling)**: definitions and unitarity proofs for the binary oracle `U_f`,
  phase oracle `U_p`, and Grover diffusion operator `D`. Numerical optimization experiments
  (Section III.A–B plots and Paddle Quantum timings) are empirical and outside theorem scope.

## Modules

| Module | Contents |
| --- | --- |
| `Papers/arxiv_2203_00546.lean` | Umbrella re-exporting all package modules |
| `Papers/arxiv_2203_00546/Defs.lean` | Core definitions (`QubitBasis`, `conjUnitary`, `loss`, `empiricalRisk`, `PerfectTraining`, `quantumRisk`, `EqUpToPhase`, `IsSufficientDataset`, `DistinguishesUnitaries`) and pure-state trace-distance identities |
| `Papers/arxiv_2203_00546/QuantumRisk.lean` | Complex 2-design Haar integral, Eqs. (5)–(6), zero-risk characterization, Remark 1 equivalence, and Eq. (1)/(4) trace-norm witness |
| `Papers/arxiv_2203_00546/PureStates.lean` | Appendix Lemma S1, Proposition 1, Appendix Corollary S1, non-orthogonal pure-state witness, and `< 2^n` pure-state insufficiency lower bound |
| `Papers/arxiv_2203_00546/LinearMixedDataset.lean` | Dataset `𝒟₁` (`ρ₀`, `ρ_j`), Appendix Lemmas S2–S3, Proposition 2, and global-phase witness |
| `Papers/arxiv_2203_00546/OptimalMixedDataset.lean` | Appendix Lemma S4, basis-independent spectral predicates, Proposition 3, deterministic DFT `t_min = 2` witness, global-phase witness, and Section III.B unitary oracles |
| `Papers/arxiv_2203_00546/HilbertSchmidtMeasure.lean` | Hilbert–Schmidt probability measure `hilbertSchmidtMeasure`, Życzkowski–Sommers complex Ginibre Wishart equivalence, unitary invariance, and complex polynomial zero-locus lemma |
| `Papers/arxiv_2203_00546/HilbertSchmidtRandom.lean` | Almost-sure full rank, nondegenerate eigenvalues, and mutually nonorthogonal eigenvectors for Hilbert–Schmidt states, and Appendix Corollary S2 |

## Result Mapping (`main.tex` to Lean)

| Source Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2203_00546.*`) |
| --- | --- |
| Eqs. (1)–(4): loss, empirical risk, quantum risk (`main.tex:391–402`) | `loss`, `empiricalRisk`, `PerfectTraining`, `quantumRisk`, `loss_pureState` |
| Eqs. (5)–(6): closed-form quantum risk (`main.tex:402–406`) | `quantumRisk_eq_one_sub_integral`, `quantumRisk_eq_one_sub_trace_sq`, `quantumRisk_qubits_eq` |
| Zero-risk characterization (`main.tex:406–409`) | `quantumRisk_eq_zero_iff_eqUpToPhase` |
| Proposition 1 (`main.tex:418–420`, proof `751–790`) | `prop_upper_bound_quantum_risk_general`, `prop_upper_bound_quantum_risk` |
| Pure-state lower bound `t_min = 2^n` (`main.tex:422–426`) | `pure_states_lt_two_pow_insufficient` |
| Eqs. (7)–(8) & Proposition 2 (`main.tex:437–460`, proof `862–864`) | `rhoPlus`, `rhoMixed`, `linearDataset`, `prop_linear_size_training_dataset`, `isSufficientDataset_linearDataset` |
| Proposition 3 (`main.tex:511–513`, proof `886–899`) | `prop_two_mixed_states_to_identity_general`, `prop_two_mixed_states_to_identity`, `isSufficientDataset_two_mixed_states`, `exists_sufficient_two_mixed_states` |
| Remark 1 (`main.tex:538–542`) | `isSufficientDataset_iff_distinguishesUnitaries`, `one_mixed_state_not_sufficient`, `pure_states_lt_two_pow_insufficient` |
| Section III.B oracles (`main.tex:635–646`) | `binaryOracle_mem_unitaryGroup`, `phaseOracle_mem_unitaryGroup`, `groverDiffusion_mem_unitaryGroup` |
| Appendix Lemma S1 (`main.tex:739–748`) | `lemma_worst_case_orthonormal_basis` |
| Appendix Corollary S1 (`main.tex:793–798`) | `corollary_pure_states_sufficient`, `exists_nonorthogonal_linearIndependent_pureStates` |
| Appendix Lemma S2 (`main.tex:803–829`) | `lemma_linear_mixed_diagonal` |
| Appendix Lemma S3 (`main.tex:834–860`) | `lemma_plus_state_makes_identity` |
| Appendix Lemma S4 (`main.tex:867–884`) | `lemma_one_mixed_state_insufficient`, `one_mixed_state_not_sufficient` |
| Appendix Corollary S2 (`main.tex:901–910`) | `hilbertSchmidtMeasure_fin_eq_map_complexGinibreLaw`, `ae_posDef_hilbertSchmidtMeasure_fin`, `ae_hasNondegenerateEigenvalues_hilbertSchmidtMeasure_fin`, `ae_eigenvectorsNonorthogonal_hilbertSchmidtMeasure_fin`, `corollary_random_hilbert_schmidt_ae_sufficient`, `corollary_random_hilbert_schmidt_ae_risk_zero`, `corollary_random_hilbert_schmidt_expected_risk_zero` |

## Upstream Libraries Used

- **`CslibFrontier`**: `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.pureState`, `Cslib.Quantum.partialTraceRight`, `Cslib.Quantum.traceDistance`, `Matrix.traceNorm`, and unitary-conjugation preservation lemmas (`CslibFrontier.Foundations.Quantum.DensityMatrix*`).
- **`TauCeti`**: `TauCeti.Probability.uniformSphereMeasure`, `TauCeti.Probability.map_sphereDirection_prod_norm_withDensity`, `LinearIsometryEquiv.map_uniformSphereMeasure`, `TauCeti.Probability.integral_pow_betaMeasure_eq_prod`, `TauCeti.Probability.properComplexGaussianMeasure`, `TauCeti.Probability.properComplexGaussianMeasure_eq_withDensity`, `TauCeti.volume_preserving_complexToRealEuclidean`, `MvPolynomial.volume_setOfPred_eval_eq_zero`, `TauCeti.Matrix.isCompact_unitaryGroup`, and `TauCeti.haarProb`.
- **`Mathlib`**: `Matrix.unitaryGroup`, `Matrix.IsHermitian.spectral_theorem` / `eigenvectorBasis` / `eigenvalues`, `Matrix.PosDef`, `Matrix.charpoly`, `Polynomial.resultant`, `Polynomial.isUnit_resultant_iff_isCoprime`, `isClosedMap_fst_of_compactSpace`, and Bochner integration.

## Formalization Notes

1. **Trace-distance normalization in Eqs. (1) and (4) (`main.tex:391, 401–402`, `arXiv:2203.00546`)**:
   The prose in Section II.A (`main.tex:389, 398`) defines the loss and quantum risk via the
   *squared trace distance* `T(ρ, σ)² = (½ ‖ρ - σ‖₁)²`, which yields `1 - |⟨φ₁ | φ₂⟩|²` on pure
   states and produces Eqs. (5) and (6) (`main.tex:402–406`). The displayed formulas in Eqs. (1)
   and (4) omit the `½` factor inside the square (`‖·‖₁²`, which is `4` times larger). We formalize
   `loss` and `quantumRisk` using the canonical trace distance `Cslib.Quantum.traceDistance` so that
   Eqs. (5) and (6) hold identically, and commit the compiling witness
   `Papers.arxiv_2203_00546.unnormalized_traceNorm_sq_ne_quantumRisk` showing that for `U = I` and
   `V = diag(1, -1)` on 1 qubit, the unnormalized integral equals `8 / 3 ≠ 2 / 3 = R_I(V)`.

2. **Global phase in Propositions 2 and 3 (`main.tex:459, 512`, `arXiv:2203.00546`)**:
   The displayed statements of Propositions 2 and 3 write `U = V` and `W = I`, while their Appendix
   proofs (`main.tex:864, 898`) and Remark 1 (`main.tex:539`) establish equality up to a global
   phase (`U† V = e^{i θ} I` and `W = e^{i θ} I`, equivalently `R_U(V) = 0`). Literal matrix
   equality does not hold because multiplying a unitary by `-1` preserves every conjugation action
   `W ρ W† = ρ`. We state Propositions 2 and 3 with `EqUpToPhase` (matching the Appendix proofs and
   giving `quantumRisk U V = 0`) and commit the compiling witnesses
   `Papers.arxiv_2203_00546.prop_linear_size_literal_eq_false`,
   `Papers.arxiv_2203_00546.prop_two_mixed_states_literal_eq_false`, and
   `Papers.arxiv_2203_00546.exists_prop_two_mixed_states_literal_eq_counterexample` using
   `V = -U` and `W = -I`.
