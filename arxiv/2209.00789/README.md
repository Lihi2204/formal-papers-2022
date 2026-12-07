# Optimizing Quantum Circuit Parameters via SDP (`arXiv:2209.00789`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Eunou Lee, *"Optimizing quantum circuit parameters via SDP"*
(`arXiv:2209.00789`), proving all definitions, lemmas, and the 0.562-approximation theorem for
Quantum Max Cut under standard Lean axioms.

## Source & Attribution

- **Title**: *Optimizing quantum circuit parameters via SDP*
- **Author(s)**: Eunou Lee
- **Copyright**: Copyright © 2022 Eunou Lee (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.00789 (`arXiv:2209.00789v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

All declarations live in `namespace Papers.arxiv_2209_00789` and are exported via
`Papers/arxiv_2209_00789.lean`:

- **`Papers/arxiv_2209_00789/Pauli.lean`**: Definitions 1–3 (`main.tex:68-129`) — single-qubit Pauli
  matrices (reusing `Cslib.Quantum.pauliX`, `pauliY`, `pauliZ`), multi-qubit tensor products and
  indexed Pauli operators `pauliAt`, weight-bounded Pauli strings `PauliString V k` (`𝒫_n(k)`),
  the Quantum Max Cut edge projector `qmcEdgeTerm` (`H_{ij}`), Hamiltonian `qmcHamiltonian`,
  and variational characterization of `qmcOpt` (`OPT = λ_max(H)`).
- **`Papers/arxiv_2209_00789/LasserreSDP.lean`**: Definitions 4–5 and Lemmas 1–4
  (`main.tex:132-379`, Appendix A.1 `main.tex:592-625`) — level-`k` quantum Lasserre SDP
  `LasserreFeasible` / `lasserreObjective`, relaxation of Quantum Max Cut (`lemma_q_lasserre`,
  `exists_lasserre_ge_qmcOpt`), counterexample to the literal repeated-`Z_i Z_j` typo
  (`lasserre_repeated_ZZ_counterexample`), vector SDP `(S)` (`SdpSolution` / `IsSdpFeasible`, with
  unordered-pair `Sym2 V` edge-vector indexing), relaxation of `L_2` in canonical dimension
  `sdpDim V = O(|V|²)` (`sdp_relaxation_of_lasserre2`), compactness and attainment of `sdpOpt`
  (`exists_optimal_sdpSolution`, `qmcOpt_le_sdpOpt`), geometric sphere identities
  (`sdpEdgeVec_norm_sq`, `v0_add_sdpEdgeVec_norm_sq`, `inner_sdpEdgeVec_adj`), and monogamy of
  entanglement (`monogamy_of_entanglement`, `monogamy_of_entanglement_adj`).
- **`Papers/arxiv_2209_00789/HyperplaneRounding.lean`**: Stage 1 of Algorithm 1 and Lemma 5
  (`main.tex:390-392, 431-449`, Appendix A.2 `main.tex:627-647`) — exact Goemans–Williamson
  spherical hyperplane rounding probability `arccos ⟨u, v⟩ / π` on `S^{N-1}` under
  `TauCeti.Probability.uniformSphereMeasure` (`uniformSphereMeasure_cut_prob`), Stage 1 measure
  `roundingMeasure` and rounding map `gwCutBit`, normalized inner product `sdpGamma`, and the cut
  probability bound `cut_prob_ge` using `Real.goemansWilliamsonConstant`.
- **`Papers/arxiv_2209_00789/CircuitGates.lean`**: Stage 2 of Algorithm 1 (`main.tex:397-400`) —
  Euler identity `exp_I_smul_of_isHermitian_sq_one` for Hermitian involutions via `NormedSpace.exp`,
  commuting 2-qubit gates `edgeGate` / `edgeGateSym2`, circuit unitary `circuitUnitary`, unit
  output state `circuitState` (`norm_circuitState`), and conjugation / site-peeling lemmas.
- **`Papers/arxiv_2209_00789/CircuitEnergy.lean`**: Lemma 6 (`lem:energy_on_edge`,
  `main.tex:455-478`, Appendix A.3 `main.tex:649-723`) — neighborhood cosine product `edgeCosProd`,
  exact edge-energy identity `energy_on_edge_exact`, sharp repaired Lemma 6 (`energy_on_edge_ge`),
  and the 4-vertex diamond-graph counterexample (`diamondGraph`,
  `energy_on_edge_counterexample_without_upper_bound`).
- **`Papers/arxiv_2209_00789/MainTheorem.lean`**: Algorithm 1 parameter map `alpha0 = 0.041`,
  `thetaParam`, `algTheta`, `algOutputState`, monogamy cosine-product bound
  `edgeCosProd_algTheta_ge`, elementary Bernstein-basis lower bound `approx_ratio_lower_bound`,
  Theorem 1 (`expected_edge_energy_ge`, `expected_energy_ge_sdp`, `main_approx_expected`,
  `main_approx_exists_state`), and a non-degenerate joint non-vacuity witness on `K₃`
  (`main_nonvacuity_witness`).

## Main Results

| Source item (`arXiv:2209.00789`, `main.tex`) | Lean declaration (`Papers.arxiv_2209_00789.*`) |
| :--- | :--- |
| Definition 1 (`def:q_max_cut`, L68–95) | `PauliType`, `pauliMatrix`, `pauliAt` |
| Definition 2 (`eq:qmc`, L96–102) | `qmcEdgeTerm`, `qmcHamiltonian`, `qmcOpt` |
| Definition 3 (L124–129) | `PauliString`, `pauliStringOp` |
| Definition 4 (`eq:lasserre`, L132–147) | `LasserreFeasible`, `lasserreObjective` (see Formalization Notes) |
| Lemma 1 (`lem:q_lasserre`, L149–156) | `lemma_q_lasserre`, `exists_lasserre_ge_qmcOpt` |
| Definition 5 (`eq:sdp`, L205–226) | `SdpSolution`, `IsSdpFeasible`, `sdpObjective`, `sdpOpt` |
| Lemma 2 (L229–260) | `sdp_relaxation_of_lasserre2`, `exists_optimal_sdpSolution`, `qmcOpt_le_sdpOpt` |
| Lemma 3 (`lem:properties_of_sdp_sol`, L264–299) | `sdpEdgeVec_norm_sq`, `v0_add_sdpEdgeVec_norm_sq`, `inner_sdpEdgeVec_adj` |
| Lemma 4 (`lem:monogamy`, L308–379) | `monogamy_of_entanglement`, `monogamy_of_entanglement_adj` |
| Algorithm 1 (`alg:alg`, L385–402) | `roundingMeasure`, `gwCutBit`, `alpha0`, `thetaParam`, `algTheta`, `circuitUnitary`, `algOutputState` |
| Lemma 5 (`lem:pr_cut`, L431–449) | `uniformSphereMeasure_cut_prob`, `cut_prob_ge` |
| Lemma 6 (`lem:energy_on_edge`, L455–478) | `energy_on_edge_exact`, `energy_on_edge_ge` (see Formalization Notes) |
| Theorem 1 (`thm:main`, L481–568) | `expected_edge_energy_ge`, `expected_energy_ge_sdp`, `main_approx_expected`, `main_approx_exists_state` |

## Formalization Notes

1. **Repeated `M(Z_i Z_j, I)` term and `k = 1` indexing in Definition 4 (`eq:lasserre`,
   `main.tex:136` and `main.tex:622`, `arXiv:2209.00789`)**: In `main.tex:136` and `main.tex:622`,
   the displayed Lasserre objective writes
   `M(I, I) - M(X_i X_j, I) - M(Z_i Z_j, I) - M(Z_i Z_j, I)` with `M(Z_i Z_j, I)` repeated instead
   of `M(Y_i Y_j, I)` (whereas `main.tex:621` immediately above has `Y_i Y_j`, as does SDP `(S)` in
   `main.tex:209`). On the two-qubit state `|00⟩` and its feasible level-2 moment matrix `M`, the
   literal repeated-`Z_0 Z_1` expression evaluates to `-1/4 < 0 = ⟨00 | H_{01} | 00⟩`, violating
   the identity in `main.tex:622` (proved under standard Lean axioms in
   `Papers.arxiv_2209_00789.lasserre_repeated_ZZ_counterexample`). Moreover, `X_i X_j` has
   Hamming weight 2 and belongs to `𝒫_n(k)` for `k ≥ 2`, while Lemma 1 is stated for all `k ∈ [n]`.
   We define `lasserreObjective` for all `k ≥ 1` using the symmetrized single-site entries
   `M(X_i, X_j)`, `M(Y_i, Y_j)`, `M(Z_i, Z_j)` and prove in `lasserreEdgeValSym2_eq_pair_form` that
   for all `k ≥ 2` and feasible `M`, this equals
   `(1/4)(M(I, I) - M(X_i X_j, I) - M(Y_i Y_j, I) - M(Z_i Z_j, I))`.
2. **Sharp angle upper bound in Lemma 6 (`lem:energy_on_edge`, `main.tex:455-474`,
   `arXiv:2209.00789`)**: Lemma 6 is stated for arbitrary circuit parameters `θ_{ij} ≥ 0`, and its
   proof in Appendix A.3 (`main.tex:654-663, 708-713`) obtains the lower bound by dropping the
   nonempty even-cardinality common-neighbor terms as nonnegative. Without an upper bound
   `θ_e ≤ π / 4`, the inequality does not hold in general: on the 4-vertex diamond graph
   (`diamondGraph`) with `θ_{01} = 0`, `θ_{02} = θ_{12} = θ_{03} = π / 4`, `θ_{13} = 3π / 4`, and
   `z = (0, 1, 0, 0)`, every parameter is nonnegative and `z_0 ≠ z_1`, yet
   `⟨φ(θ) | 4 H_{01} | φ(θ)⟩ = 0 < 1` (proved under standard Lean axioms in
   `Papers.arxiv_2209_00789.energy_on_edge_counterexample_without_upper_bound`). We first prove
   the exact identity `energy_on_edge_exact` for all real `θ` without dividing by `cos(2 θ_{ik})`,
   and then prove the repaired Lemma 6 (`energy_on_edge_ge`) under the sharp hypothesis
   `∀ e ∈ G.edgeFinset, 0 ≤ θ e ∧ θ e ≤ Real.pi / 4`. Since Algorithm 1 chooses
   `θ_e = arccos(exp(-α₀ max(γ_e, 0))) / 2 ∈ [0, π / 4]` (`thetaParam_bounds`), Theorem 1
   (`main_approx_expected` and `main_approx_exists_state`) holds unconditionally without change.
