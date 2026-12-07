# Quantum Approximate Optimization Algorithm with Sparsified Phase Operator (`arXiv:2205.00118`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, quantum circuit constructions, resource counts,
graph-sparsification guarantees, energy-level alignment analysis, and two-parameter Cut/Random Cut
QAOA dominance theorems from Xiaoyuan Liu, Ruslan Shaydulin, and Ilya Safro, *Quantum Approximate
Optimization Algorithm with Sparsified Phase Operator* (`arXiv:2205.00118`).

All formalized theorems are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s. Empirical numerical benchmarks and plots in
Figs. 2–8 of the source paper (conducted with `QAOAKit`, SciPy `L-BFGS-B`, `Networkit`, and
`gSparse`) are experimental evaluations and are not formalized.

## Source & Attribution

- **Title**: *Quantum Approximate Optimization Algorithm with Sparsified Phase Operator*
- **Author(s)**: Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro
- **Copyright**: Copyright © 2022 Xiaoyuan Liu, Ruslan Shaydulin, Ilya Safro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00118 (`arXiv:2205.00118v1`); DOI: https://doi.org/10.1109/QCE53715.2022.00032
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

| Module | Contents |
| :--- | :--- |
| [Papers/arxiv_2205_00118.lean](Papers/arxiv_2205_00118/) | Top-level entry point re-exporting all six submodules. |
| [Defs.lean](Papers/arxiv_2205_00118/Defs.lean) | MaxCut combinatorics, Pauli/MaxCut/mixer Hamiltonians (`Cslib.Quantum`), unitary phase/mixer operators, Standard/Sparse/Cut/Random Cut QAOA states, expectation values, approximation ratios, and optimal parameter suprema. |
| [Gates.lean](Papers/arxiv_2205_00118/Gates.lean) | Basis gate set `{R_x, R_y, R_z, CNOT, H}` over `Cslib.Quantum.Circuit`, Hadamard initial-state layer, edge phase gadgets, mixer layers, and half-angle convention analysis (`fig:circuit`, `main.tex:87-99`). |
| [Circuit.lean](Papers/arxiv_2205_00118/Circuit.lean) | Full `p`-level Standard/Sparse/Cut QAOA circuits, exact gate and CNOT counts (`2 p |E|`), sparsification gate-reduction bounds and `2/3`-ratio depth equivalence, Cut QAOA resource equality, and `ZZ`-reparameterization invariance. |
| [Sparsification.lean](Papers/arxiv_2205_00118/Sparsification.lean) | `ε`-cut-sparsifier preservation guarantees, `2`-colorability of `cutSubgraph`, optimal-cut and ground-state preservation under optimal non-cut edge deletion, quantitative optimal-cut edge loss under suboptimal initialization, and Algorithm 2 Bernoulli distributions and expectations. |
| [EnergyAlignment.lean](Papers/arxiv_2205_00118/EnergyAlignment.lean) | Energy levels `S(k, G)`, literal and prefix alignment counts, connected-graph counterexamples for `main.tex:229-231`, and sharp one-sided ground-state inclusion theorems. |
| [CutQAOA.lean](Papers/arxiv_2205_00118/CutQAOA.lean) | Global `ℤ/2ℤ` bit-flip symmetry, Cut QAOA and Random Cut QAOA reductions and optimal-expectation/approximation-ratio dominance theorems, depth monotonicity, `1/2` random-cut baseline, and concrete witnesses on `K₃` and `chordedC4`. |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2205_00118`.

| Source item (`main.tex`) | Lean declaration(s) | Summary |
| :--- | :--- | :--- |
| §2.1 QAOA formalism (`eq:qaoa_trial_state`, `eq:approximationratio`, L56–73) | `mixerHamiltonian`, `phaseOp`, `mixerOp`, `plusState`, `qaoaTrialState`, `expectation`, `approxRatio`, `optQAOAExpectation`, `optQAOAApproxRatio`, `norm_qaoaTrialState`, `approxRatio_le_one` | `p`-level QAOA trial state, unitarity/norm preservation, expectation value `⟨γ, β | H | γ, β⟩`, and approximation ratio `ρ ∈ [0, 1]`. |
| §2.2 MaxCut Hamiltonian (`eq:maxcut_hamiltonian`, L75–79) | `cutValue`, `maxCutValue`, `optimalCuts`, `maxCutHamiltonian`, `maxCutHamiltonian_eq_diagonal`, `expectation_maxCut`, `expectation_maxCut_le_maxCutValue`, `expectation_maxCut_eq_maxCutValue_iff` | Diagonal computational-basis action `H|x⟩ = C(x)|x⟩`, upper bound `C_max`, and support characterization of optimal states. |
| §2.3 MaxCut QAOA circuit & Fig. 1 (`fig:circuit`, L82–99) | `qaoaBasisGateSet`, `hadamardLayer`, `hadamardLayer_eval_zero`, `edgePhaseCircuit`, `edgePhaseOp_eq_globalPhase_mul_circuit`, `mixerLayer`, `mixerLayer_matrix`, `maxCutQAOACircuit`, `maxCutQAOACircuit_run`, `maxCutQAOACircuit_expectation`, `cnotCount_maxCutQAOACircuit`, `optQAOAExpectation_zz_eq_maxCut` | Gate-level realization over `{R_x, R_y, R_z, CNOT, H}`, exact gate count `n + p(3|E| + n)` and CNOT count `2 p |E|`, and equivalence under `ZZ` reparameterization (see Formalization Notes). |
| §2.4 Graph `ε`-sparsification (L101–107, 131) | `IsEpsSparsifier`, `IsCutSparsifier`, `isCutSparsifier_maxCutValue_bounds`, `isCutSparsifier_optimalCut_approx`, `isEpsSparsifier_of_isCutSparsifier` | `(1 ± ε)` preservation of `C_max` and `(1 - ε) C_max(G₀)` guarantee for optimal cuts of an unweighted `ε`-cut-sparsifier. |
| §3.1–3.2 Algorithm 1 (Sparse QAOA, `alg:sparse_qaoa`, L147, 160–171, 202) | `cutSubgraph`, `sparseQAOAState`, `cutSubgraph_colorable`, `maxCutValue_cutSubgraph`, `maxCutValue_eq_of_optimal_nonCut_deleted`, `optimalCuts_subset_of_optimal_nonCut_deleted`, `card_removed_optimalCut_edges_ge_gap`, `exists_optimalCut_edge_removed_of_suboptimal`, `cnotCount_sparsified`, `cnotCount_depth_scaling_two_thirds` | Bipartiteness of `cutSubgraph`, exact `C_max` and ground-state preservation for optimal cuts, quantitative optimal-cut edge loss `≥ C_max(G) - C(x₀)` for suboptimal cuts, strict gate reduction, and `2/3`-edge depth-scaling equivalence (`p = 2` vs `p = 3`, etc.). |
| §3.2 Algorithm 2 (Random Sparse QAOA, `alg:random_sparse_qaoa`, L182–192) | `bernoulliSubsetWeight`, `sum_powerset_bernoulliSubsetWeight`, `expected_remainingEdges_randomSparse`, `expected_cnotCount_randomSparse`, `sum_powerset_bernoulliSubsetWeight_zero`, `sum_powerset_bernoulliSubsetWeight_one`, `randomSparseQAOA_preserves_optimalCuts` | Normalized Bernoulli removal distribution, exact expected edge and CNOT counts, `p_e = 0` (Standard) and `p_e = 1` (Sparse) limits, and realization-wise optimal-cut preservation. |
| §3.4 Energy levels alignment (L225–231) | `sortedCutValues`, `energyLevel`, `IsEnergyLevelAligned`, `alignedEnergyLevelsLiteral`, `alignedEnergyLevelsPrefix`, `energyLevel_one_eq_optimalCuts`, `optimal_of_groundState_subset`, `aligned_of_optimal_nonCut_deleted` | Energy-level sets `S(k, G)`, alignment predicates, counterexamples to the unrefined remark at L229–231, and sharp one-sided ground-state inclusion repair (see Formalization Notes). |
| §3.5 Algorithms 3–4 (Cut QAOA & Random Cut QAOA, `alg:cut_qaoa`, `alg:random_cut_qaoa`, L241–263) | `twoParamPhaseOp`, `twoParamQAOAState`, `cutQAOAState`, `randomCutQAOAState`, `cutQAOACircuit`, `cutQAOACircuit_length_eq_standard`, `cnotCount_cutQAOACircuit_eq_standard`, `cutQAOACircuit_expectation`, `cutQAOAState_diag_angle`, `cutQAOAState_right_zero`, `optStandardQAOA_le_optCutQAOA`, `optSparseQAOA_le_optCutQAOA`, `optApproxRatio_standard_le_cutQAOA`, `expected_optRandomCutQAOA_ge_standard`, `expected_optRandomCutQAOA_ge_randomSparse`, `globalBitFlip_fix_qaoaTrialState`, `optQAOAExpectation_mono_depth`, `half_le_optQAOAApproxRatio` | Exact resource parity with Standard QAOA, special-case reductions at `γ₁ = γ₂` and `γ₂ = 0` / `γ₁ = 0`, deterministic and expected dominance in optimal energy and approximation ratio, `ℤ/2ℤ` bit-flip invariance, depth monotonicity, and `ρ ≥ 1/2` baseline. |

## Formalization Notes

1. **Rotation-angle conventions in §2.3 (`main.tex:59, 86-99`, `fig:circuit`, `arXiv:2205.00118`):**
   Under the standard half-angle gate convention $R_z(\theta) = \exp(-i (\theta / 2) Z)$ and
   $R_x(\theta) = \exp(-i (\theta / 2) X)$, the two-qubit circuit $\mathrm{CNOT} \cdot R_z(2\gamma)
   \cdot \mathrm{CNOT}$ in Fig. 1 implements $\exp(-i \gamma \sigma_i^z \sigma_j^z)$
   (`Papers.arxiv_2205_00118.fig1_circuit_eq_exp_zz`, matching `main.tex:143, 202`), rather than
   $\exp(-i \gamma (I - \sigma_i^z \sigma_j^z) / 2)$ from `main.tex:87`, which equals
   $\exp(-i \gamma / 2) \cdot \mathrm{CNOT} \cdot R_z(-\gamma) \cdot \mathrm{CNOT}$
   (`Papers.arxiv_2205_00118.edgePhaseOp_eq_globalPhase_mul_circuit`). Likewise,
   $U(B, \beta) = \exp(-i \beta \sum_j \sigma_j^x)$ is implemented by $R_x(2\beta)$ on each qubit
   (`Papers.arxiv_2205_00118.mixerLayer_matrix`) rather than $R_x(\beta)$ (`main.tex:89`).
   Both factor-of-two/sign discrepancies are impossible to reconcile even up to global phase at
   generic angles such as $\gamma = \pi / 2$ and $\beta = \pi / 2$, as verified by
   `Papers.arxiv_2205_00118.fig1_circuit_ne_globalPhase_edgePhaseOp` and
   `Papers.arxiv_2205_00118.rx_beta_ne_globalPhase_mixerOp`. Reparameterizing $\gamma \mapsto
   -\gamma / 2$ (and $\beta \mapsto \beta / 2$) leaves the optimal $p$-level QAOA objective
   strictly invariant (`Papers.arxiv_2205_00118.optQAOAExpectation_zz_eq_maxCut`).

2. **Energy-level alignment and ground-state optimality in §3.4 (`main.tex:229-231`, `arXiv:2205.00118`):**
   Section 3.4 defines level $k$ of $G$ and $G'$ to be aligned when
   $S(k, G) \subseteq S(k, G')$ or $S(k, G') \subseteq S(k, G)$, defines the number of aligned
   energy levels as the largest $k$ such that the $k$th levels are aligned, and remarks at
   `main.tex:231` that *"if the number of aligned energy levels is not zero, the optimal solutions
   of the sparsified graph are also optimal for the original graph."* Two concrete connected
   4-vertex counterexamples show that this remark requires both prefix alignment and one-sided
   inclusion $S(1, G') \subseteq S(1, G)$:
   - Under the literal non-prefix wording (`alignedEnergyLevelsLiteral`), the chorded 4-cycle
     `chordedC4` and its connected spanning 3-edge path `path4Subgraph ≤ chordedC4` both have 4
     distinct cut levels whose bottom level $S(4) = \{0000, 1111\}$ agrees, giving
     `alignedEnergyLevelsLiteral chordedC4 path4Subgraph = 4 ≠ 0` while their optimal-cut sets
     `optimalCuts chordedC4` and `optimalCuts path4Subgraph` are completely disjoint
     (`Papers.arxiv_2205_00118.counterexample_literal_aligned_disjoint_ground_states`).
   - Even under prefix alignment (`alignedEnergyLevelsPrefix`), the symmetric inclusion permits
     $S(1, G) \subsetneq S(1, G')$: for `chordedC4` and its connected 4-edge spanning subgraph
     `pawGraph ≤ chordedC4`, we have `1 ≤ alignedEnergyLevelsPrefix chordedC4 pawGraph`, yet
     `![true, true, false, true] ∈ optimalCuts pawGraph` is strictly suboptimal for `chordedC4`
     (`Papers.arxiv_2205_00118.counterexample_prefix_aligned_nonoptimal_ground_state`).
   - **Sharp repair:** Under one-sided ground-state inclusion $S(1, G') \subseteq S(1, G)$, every
     optimal cut of $G'$ is optimal for $G$ (`Papers.arxiv_2205_00118.optimal_of_groundState_subset`),
     and this one-sided inclusion holds automatically whenever $x_0 \in \mathrm{optimalCuts}(G)$
     and $\mathrm{cutSubgraph}(G, x_0) \le G' \le G$
     (`Papers.arxiv_2205_00118.aligned_of_optimal_nonCut_deleted`).

## Upstream Dependencies

- **`Cslib` / `CslibFrontier`**: `Cslib.Quantum.pauliXPow`, `Cslib.Quantum.pauliZPow`,
  `Cslib.Quantum.ket`, `Cslib.Quantum.Gate`, `Cslib.Quantum.PlacedGate`, `Cslib.Quantum.Circuit`,
  `Cslib.Quantum.Circuit.matrix`, `Cslib.Quantum.Circuit.eval`, `Cslib.Quantum.Circuit.run`,
  `Cslib.Quantum.Circuit.IsOver`, `Cslib.Quantum.Gate.hadamard`, `Cslib.Quantum.Gate.cnot`,
  `Cslib.BitString.signVal`, and `Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM`.
- **`Mathlib`**: `SimpleGraph`, `SimpleGraph.edgeFinset`, `SimpleGraph.Coloring`,
  `SimpleGraph.Colorable`, `SimpleGraph.Connected`, `EuclideanSpace`, `Matrix.toEuclideanCLM`,
  `Matrix.IsHermitian`, `Matrix.unitaryGroup`, `NormedSpace.exp`, `Matrix.exp_diagonal`,
  `Matrix.exp_add_of_commute`, `Matrix.exp_sum_of_commute`, and `Finset.sort`.
