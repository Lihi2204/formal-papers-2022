# Lower bounds for adiabatic quantum algorithms by quantum speed limits

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Jyong-Hao Chen, *Lower bounds for adiabatic quantum algorithms
by quantum speed limits* (`arXiv:2207.01604v1`, Phys. Rev. Research 5, 033175, 2023).

All main-text results, Footnotes 2 and 3, and Supplemental Material Sections S1–S5 are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with
zero `sorry`s, zero custom axioms, and zero megatheorems. Three minor discrepancies in the compiled
source preprint (`arXiv:2207.01604v1`) are documented with compiling counterexamples and sharp
repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Lower bounds for adiabatic quantum algorithms by quantum speed limits*
- **Author(s)**: Jyong-Hao Chen
- **Copyright**: Copyright © 2022 Jyong-Hao Chen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.01604 (`arXiv:2207.01604v1`); DOI: https://doi.org/10.1103/physrevresearch.5.033175
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2207_01604` across the five standalone modules
under `Papers/arxiv_2207_01604/`:

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2207_01604.QuantumSpeedLimit` | General complex Hilbert-space adiabatic formalism, first-principles proof of the Mandelstam–Tamm quantum speed limit and fidelity bound, runtime lower bounds (schedule-dependent and schedule-free), moments condition (`⟨H₁²⟩₀ = ⟨H₁⟩₀`), Footnote 2, and a non-commuting 2D joint non-vacuity witness. |
| `Papers.arxiv_2207_01604.TypeIAlgorithms` | Type-I projector Hamiltonians (`I - P₁`), adiabatic Deutsch–Jozsa algorithms (Das et al. with repaired normalization and Wei–Ying), and the adiabatic Bernstein–Vazirani algorithm (Supplemental Material Section S3). |
| `Papers.arxiv_2207_01604.TypeIIAndIsing` | Type-II diagonal cost Hamiltonians (`diag(h)`), Footnote 3 (Frobenius vs. nuclear/trace norm equivalence for nonnegative costs), adiabatic Grover search (Type-II/Type-I equivalence and `Ω(√(N/M))` scaling), and the periodic 1D Ising chain (Supplemental Material Section S2). |
| `Papers.arxiv_2207_01604.CliqueAlgorithm` | Adiabatic `k`-clique and triangle-finding algorithms on Dicke initial states, Childs's cost `h_C`, deformed Boolean cost `h = min(h_C, 1)` yielding `Ω(√(C(n,k)/M)) = Θ(n^{k/2})` and `Θ(n^{3/2})`, finite Erdős–Rényi `G(n, p)` mean-field analysis (Section S5.1), and combinatorial multiplicity identities (Section S5.2). |
| `Papers.arxiv_2207_01604.SpectralGap` | Exact spectral gap `g(H_s) = √(1 - 4s(1 - s)(1 - |⟨φ₁|φ₀⟩|²))` of two-projector adiabatic Hamiltonians, attainment of `g_min = |⟨φ₁|φ₀⟩|` at `s = 1/2`, equivalence with the QSL bound, and specializations to 1-item Grover and Wei–Ying Deutsch–Jozsa. |

## Upstream Reuse

The formalization directly builds on canonical carriers from `Mathlib` and `CslibFrontier` /
`Cslib`:

- `Cslib.Quantum.ket`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.pauliZPow`
  (`CslibFrontier.Foundations.Quantum.{Measurement,Pauli,PauliTwirl}`)
- `Cslib.BitString`, `Cslib.BitString.IsBalanced`, `Cslib.BitString.equivFin`,
  `Cslib.BitString.signVal`, `Cslib.BitString.bitVal`, `Cslib.BitString.weight`,
  `Cslib.BitString.weightLayer` (`CslibFrontier.Foundations.Data.BitString.*`)
- `Matrix.traceNorm`, `Matrix.traceNorm_eq_max_re_trace`,
  `Matrix.re_trace_conjTranspose_mul_le_traceNorm`
  (`CslibFrontier.Foundations.LinearAlgebra.Matrix.PolarDecomposition`)
- `InnerProductSpace.rankOne`, `Matrix.frobeniusSeminormedAddCommGroup`,
  `SimpleGraph.IsNClique`, `SimpleGraph.cliqueFinset`, `LinearMap.IsSymmetric.eigenvalues`,
  `Asymptotics.IsTheta` (`Mathlib`)

## Paper-to-Lean Mapping

| Paper reference (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2207_01604` |
| :--- | :--- |
| Fidelity & Mandelstam–Tamm QSL (`main.tex:125-209`, Section S1 `main.tex:916-959`) | `fidelity_sub_overlap_le_sin_buresAngle`, `buresAngle_le_uncertaintyIntegral`, `fidelity_sub_overlap_le_sin_cappedUncertaintyIntegral`, `runtime_lower_bound` |
| Adiabatic evolution & schedule-dependent / schedule-free runtime lower bounds (`main.tex:86-90, 212-263`) | `adiabaticHamiltonian`, `scheduleAvg`, `uncertaintyIntegral_adiabaticHamiltonian`, `adiabatic_runtime_lower_bound`, `adiabatic_runtime_lower_bound_schedule_free`, `adiabatic_runtime_lower_bound_nonvacuous` |
| Moments condition `⟨H₁²⟩₀ = ⟨H₁⟩₀` & `1 / δV ≥ 2` (`main.tex:286-336`) | `SatisfiesMomentsCondition`, `expectVal_mem_Icc_of_momentsCondition`, `quantumUncertainty_of_momentsCondition`, `two_le_inv_quantumUncertainty_of_momentsCondition`, `not_tendsto_inv_quantumUncertainty_zero` |
| Footnote 2 (`H₁² = -H₁ ⇒ (I + H₁)² = I + H₁`, `main.tex:299-303`) | `satisfiesMomentsCondition_of_isIdempotent`, `isIdempotent_one_add_of_sq_eq_neg` |
| Type-I projector Hamiltonians (`main.tex:373-386`) | `typeIHamiltonian`, `rankOneProjector`, `typeIHamiltonian_satisfiesMomentsCondition`, `expectVal_typeIHamiltonian_rankOne`, `quantumUncertainty_typeIHamiltonian_rankOne` |
| Adiabatic Deutsch–Jozsa (Das et al., `main.tex:388-450`) | `djBalanceParam`, `dasRawFinalState`, `das_raw_state_counterexample`, `dasFinalState`, `das_overlap_sq`, `das_quantumUncertainty`, `das_inv_quantumUncertainty_bounds`, `das_inv_quantumUncertainty_isTheta` |
| Adiabatic Deutsch–Jozsa (Wei–Ying, `main.tex:452-499`) | `weiYingFinalState`, `weiYing_overlap_sq`, `weiYing_quantumUncertainty`, `weiYing_inv_quantumUncertainty` |
| Adiabatic Bernstein–Vazirani (Section S3, `main.tex:1028-1125`) | `bvOracle`, `bvProj`, `bvFinalHamiltonian`, `bvGroundState`, `bvInitialState`, `bvInitialHamiltonian`, `bv_expectVal`, `bv_quantumUncertainty`, `bv_inv_quantumUncertainty` |
| Type-II diagonal cost Hamiltonians (`main.tex:500-578`) | `diagonalCostOp`, `diagonalCostMatrix`, `costMean`, `costSqMean`, `expectVal_diagonalCostOp_uniform`, `expectVal_diagonalCostOp_sq_uniform`, `quantumUncertainty_diagonalCostOp_uniform`, `typeII_moments_consequences` |
| Footnote 3 (Frobenius vs. nuclear norm, `main.tex:539-549`) | `frobeniusNormSq_diagonalCostMatrix`, `traceNorm_diagonalCostMatrix`, `frobeniusNormSq_eq_traceNorm_iff_moments_of_nonneg`, `footnote_frobenius_traceNorm_signed_counterexample` |
| Adiabatic Grover search (`main.tex:579-600`, Section S4 `main.tex:1128-1187`) | `groverCost`, `groverProj`, `groverHamiltonian_eq_typeI`, `groverFinalState`, `grover_overlap_sq`, `grover_moments`, `grover_quantumUncertainty_and_bound`, `grover_inv_quantumUncertainty_le` |
| Periodic 1D Ising chain (Section S2, `main.tex:962-1025`) | `pauliZOp`, `pauliZOp_plusState`, `pauliZOp_minusState`, `isingBond`, `isingHamiltonian`, `ising_expectVal`, `ising_expectVal_sq`, `ising_quantumUncertainty`, `ising_two_site_counterexample`, `ising_tendsto_inv_quantumUncertainty_zero` |
| Adiabatic `k`-clique initial Hamiltonian & Dicke ground state (`main.tex:624-649`) | `VertexPair`, `dickeState`, `cliqueInitialHamiltonian`, `cliqueInitialHamiltonian_dickeState`, `cliqueInitialHamiltonian_ground_bound` |
| Childs's cost `h_C`, deformed cost `h = min(h_C, 1)`, `Ω(n^{k/2})` & `Ω(n^{3/2})` (`main.tex:651-771`) | `childsCost`, `childsCost_eq_zero_iff_isNClique`, `deformedCliqueCost`, `deformedCliqueCost_eq_min`, `deformedCliqueCost_eq_ite`, `deformedClique_moments`, `deformedClique_quantumUncertainty_and_bound`, `clique_lower_bound_isTheta`, `triangle_finding_lower_bound_isTheta` |
| Erdős–Rényi `G(n, p)` mean-field analysis (Section S5.1, `main.tex:1190-1496`) | `graphOf`, `erWeight`, `erExpect`, `erExpect_edge`, `erExpect_edge_sq`, `erExpect_edge_mul_of_ne`, `erExpect_childsCost_mean`, `erExpect_childsCost_sq_mean`, `erExpect_childsCost_half`, `meanField_uncertainty`, `meanField_ratio_five_six`, `meanField_rescaled_uncertainty` |
| Combinatorial multiplicity analysis (Section S5.2, `main.tex:1498-1554`) | `cliqueMultiplicity`, `erExpect_card_childsCostNat_eq`, `sum_cliqueMultiplicity`, `cliqueMultiplicity_first_moment`, `cliqueMultiplicity_second_moment` |
| Spectral gap comparison (`main.tex:775-825`) | `spectralGap`, `twoProjectorHamiltonian`, `spectralGap_twoProjectorHamiltonian`, `spectralGap_twoProjectorHamiltonian_ge_and_min`, `spectralGap_qsl_equivalence`, `spectralGap_grover_single_item`, `spectralGap_weiYing` |

## Formalization Notes

1. **Normalization factor in the Das et al. adiabatic Deutsch–Jozsa final state**
   (Eq. (14) in `arXiv:2207.01604v1`, `main.tex:394-399`):
   The preprint prints
   `|\Phi_1⟩ = \mu_f |0⟩ + ((1 - \mu_f) / \sqrt{N}) \sum_{i=1}^{N-1} |i⟩`.
   For a balanced function `f` (`\mu_f = 0`) and `n \ge 1`, the sum has `N - 1` terms, so this
   literal state has squared norm `1 - 1 / N \ne 1` and squared overlap with `|\Phi_0⟩` equal to
   `(1 - 1 / N)^2` rather than `1 - 1 / N` as used in Eq. (15) (`main.tex:431-445`).
   - **Witnesses**: `Papers.arxiv_2207_01604.dasRawFinalState_norm_sq_balanced`,
     `Papers.arxiv_2207_01604.dasRawFinalState_overlap_sq_balanced`, and
     `Papers.arxiv_2207_01604.das_raw_state_counterexample`.
   - **Repair**: Replacing `\sqrt{N}` by `\sqrt{N - 1}` (the unit-normalized state of Das et al.,
     2002) in `Papers.arxiv_2207_01604.dasFinalState` restores unit norm
     (`Papers.arxiv_2207_01604.norm_dasFinalState`), the overlap identity
     `|\langle \Phi_1 | \Phi_0 \rangle|^2 = 1 - 1 / N`
     (`Papers.arxiv_2207_01604.das_overlap_sq_balanced`), and the scaling
     `1 / \delta V_n = \Theta(\sqrt{N})`
     (`Papers.arxiv_2207_01604.das_inv_quantumUncertainty_isTheta`).

2. **Nonnegativity hypothesis in Footnote 3 (Frobenius vs. nuclear norm)**
   (`main.tex:539-549`, referencing `main.tex:501` where `h : \{0, 1\}^n \to \mathbb{R}`, in
   `arXiv:2207.01604v1`):
   Footnote 3 states that the moments condition `\overline{h^2} = \overline{h}` can be expressed
   as `\|H_1\|_F^2 = \|H_1\|_*`. For a real diagonal matrix `H_1 = \mathrm{diag}(h(z))`,
   `\|H_1\|_F^2 = \sum_z h(z)^2` whereas the nuclear (trace) norm is
   `\|H_1\|_* = \sum_z |h(z)|`, which differs from `\sum_z h(z)` whenever `h` takes negative
   values.
   - **Witness**: `Papers.arxiv_2207_01604.footnote_frobenius_traceNorm_signed_counterexample`
     (`n = 1`, `h(\mathrm{false}) = -1`, `h(\mathrm{true}) = 1`, where
     `\|H_1\|_F^2 = 2 = \|H_1\|_*` while `\overline{h^2} = 1 \ne 0 = \overline{h}`).
   - **Repair**: Under `∀ z, 0 ≤ h z`, the equivalence holds unconditionally
     (`Papers.arxiv_2207_01604.frobeniusNormSq_eq_traceNorm_iff_moments_of_nonneg`).

3. **Ring-size condition `n ≥ 3` for the periodic 1D Ising chain**
   (Supplemental Material Section S2, `main.tex:962-1025` in `arXiv:2207.01604v1`):
   For the periodic nearest-neighbor Ising Hamiltonian `H_1 = -\sum_{i=0}^{n-1} Z_i Z_{i+1}`
   (with `Z_n \equiv Z_0`), Section S2 derives `\langle \Phi_0 | H_1 | \Phi_0 \rangle = 0`,
   `\langle \Phi_0 | H_1^2 | \Phi_0 \rangle = n`, and `\delta V_n = \sqrt{n}` without stating a
   minimum chain length. While `\langle \Phi_0 | H_1 | \Phi_0 \rangle = 0` holds for all `n \ge 2`,
   on a periodic `n = 2` ring the two bonds `Z_0 Z_1` and `Z_1 Z_0` coincide (`H_1 = -2 Z_0 Z_1`),
   so all cross terms contribute `+1` and yield `\langle \Phi_0 | H_1^2 | \Phi_0 \rangle = 4 \ne 2`
   and `\delta V_2 = 2 \ne \sqrt{2}` (similarly, for `n = 1`, `H_1 = -I` gives
   `\langle \Phi_0 | H_1 | \Phi_0 \rangle = -1 \ne 0` and `\delta V_1 = 0`).
   - **Witness**: `Papers.arxiv_2207_01604.ising_two_site_counterexample` (`n = 2`).
   - **Repair**: Explicitly require `2 ≤ n` in `Papers.arxiv_2207_01604.ising_expectVal` and
     `3 ≤ n` in `Papers.arxiv_2207_01604.ising_expectVal_sq` and
     `Papers.arxiv_2207_01604.ising_quantumUncertainty`; the asymptotic limit
     `1 / \delta V_n \to 0` as `n \to \infty` (`Papers.arxiv_2207_01604.ising_tendsto_inv_quantumUncertainty_zero`)
     holds unconditionally.
