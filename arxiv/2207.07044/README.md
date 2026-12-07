# A Rapidly Mixing Markov Chain from Any Gapped Quantum Many-Body System

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Sergey Bravyi, Giuseppe Carleo, David Gosset, and Yinchen Liu,
*"A rapidly mixing Markov chain from any gapped quantum many-body system"* (`arXiv:2207.07044`,
DOI `10.22331/q-2023-11-07-1173`).

All definitions, lemmas, facts, theorems, and appendices proved in the source paper are formalized
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorem axioms.

## Source & Attribution

- **Title**: *A rapidly mixing Markov chain from any gapped quantum many-body system*
- **Author(s)**: Sergey Bravyi, Giuseppe Carleo, David Gosset, Yinchen Liu
- **Copyright**: Copyright © 2022 Sergey Bravyi, Giuseppe Carleo, David Gosset, Yinchen Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.07044 (`arXiv:2207.07044`); DOI: https://doi.org/10.22331/q-2023-11-07-1173
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2207_07044` and are re-exported by
`Papers/arxiv_2207_07044.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | `BitString n`, spectral gap API, $k$-local Hamiltonians and exact binomial sparsity ($\sum_{j=1}^k \binom{n}{j} \le n^k$), fixed-node Hamiltonian $F$ and CTMC generator $G$, stoquasticity, Pauli operators, Heisenberg & Haldane-Shastry definitions |
| `RealReduction.lean` | Lemma 1 (`lemma_reduction_to_real`), single-oracle-call formula for $H_{\mathrm{R}}$, and global phase selection (`exists_phase_realLift0_posSupport`) |
| `FixedNodeAndMixing.lean` | Lemma 2 (`lemma_fixed_node`), Lemma 3 (`lemma_generator_matrix`), detailed balance Eq. `(db)`, Theorem 1 (`theorem_rapid_mixing`, `theorem_rapid_mixing_fixedNode`), and `Cslib.Probability.PMF` bridge |
| `Gillespie.lean` | Exact holding-time substitution (`uniform_holding_time_integral`), Dyson flip-count series $P_k(t)$, Fact 1 (`fact_gillespie_output`), Kolmogorov forward ODE, and Lemma 4 (`lemma_average_flips`) |
| `Sampling.lean` | Off-diagonal quadratic bound Eq. `(norm_od)` (`neg_fixedNodeOffDiag_quadForm_le`), truncated Gillespie error conditioning, Theorem 2 (`theorem_ground_state_sampling`), and Appendix C autocorrelation variance identity (`estimator_variance_eq_autocorrelation`) |
| `MajoranaAndPfaffian.lean` | Jordan-Wigner Majorana operators, CAR, fermion parity, Hilbert-Schmidt expansion, Pfaffian congruence & Laplace expansion, Wick's theorem (`IsFreeFermionState`) |
| `FreeFermion.lean` | Real skew-symmetric orthogonal block-diagonalization and Bravyi's two-way quadratic characterization (`isFreeFermionState_iff_definiteParity_and_bravyiQuadratic`) |
| `FreeFermionFacts.lean` | Bit-string formula for $\Lambda(|\phi\rangle \otimes |\phi\rangle)$, Fact 2 (`fact_free_fermion_four_qubit`), Fact 3 (`fact_free_fermion_diag_closed`), and subset projection closure (`isFreeFermionState_project_subset`) |
| `HaldaneShastry.lean` | Eq. `(example4)` (`haldaneShastryState_four_amplitudes`) and Appendix A Lemma (`lemma_haldane_shastry_not_free_fermion`) for all $n = 4m \ge 4$ |
| `SignProblem.lean` | Appendix B sign problem (`heisenbergHamiltonian_not_stoquastic`, `heisenbergHamiltonian_local_unitary_not_stoquastic` for all $n \ge 3$), sharp $n = 2$ stoquastic witness, Section 3 Haldane-Shastry translation invariance / Eq. `(eq:md)` / Metropolis-Hastings detailed balance, and unconditional non-degenerate joint-hypothesis non-vacuity witnesses |

## Correspondence with Source Paper (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2207_07044.*`) |
| :--- | :--- |
| $k$-local Hamiltonian & sparsity (L131–138, L711) | `IsKLocalTerm`, `IsKLocalHamiltonian`, `card_offDiagHammingBall_le_pow` |
| Lemma 1 (`lem:real`, L276–329) | `lemma_reduction_to_real`, `realReducedHamiltonian_entry_from_ratio`, `exists_phase_realLift0_posSupport` |
| Fixed-node Hamiltonian $F$ (Eq. `(fixed_node_def)`, L356–366) | `fixedNodeHamiltonian`, `fixedNodeOffDiag` |
| Lemma 2 (`lemma:fixed_node`, L368–425) | `lemma_fixed_node`, `fixedNodeHamiltonian_sub_quadForm_eq` |
| Generator matrix $G$ (Eq. `(G)`, L477–482) | `fixedNodeGenerator`, `isMetzler_fixedNodeGenerator`, `sum_col_fixedNodeGenerator` |
| Lemma 3 (`lemma:gen`, L484–518) | `lemma_generator_matrix`, `exp_fixedNodeGenerator_eq_conj`, `charpoly_fixedNodeGenerator` |
| Detailed balance Eq. `(db)` (L527) | `ctmc_detailed_balance` |
| Theorem 1 (`thm:main1`, L222–238, L521–586) | `theorem_rapid_mixing`, `theorem_rapid_mixing_fixedNode`, `cslib_dist_pmfOfRealDist_le` |
| Algorithm 1 (Gillespie, L595–627) & Fact 1 (L631–636) | `uniform_holding_time_integral`, `gillespieFlipMatrix`, `fact_gillespie_output` |
| Lemma 4 (`lemma:avg_flips`, L641–681) | `lemma_average_flips` |
| Eq. `(norm_od)` (L709–713) | `neg_fixedNodeOffDiag_quadForm_le` |
| Theorem 2 (`thm:main`, L248–260, L726–750) | `theorem_ground_state_sampling` |
| Section 3 Haldane-Shastry & Eq. `(eq:md)` (L756–814) | `haldaneShastryHamiltonian`, `haldaneShastryCoeff_pos`, `haldaneShastryState_shift_norm_sq`, `haldaneShastry_avg_correlator_eq` |
| Section 3 Metropolis-Hastings (L855–857) | `mhAccept`, `metropolisHastings_detailed_balance`, `card_half_filling_two_flips` |
| Appendix A Majorana/Pfaffian & Wick (L935–967) | `majoranaOp`, `pfaffian`, `pfaffian_congruence`, `pfaffian_laplace`, `IsFreeFermionState`, `isFreeFermionState_iff_definiteParity_and_bravyiQuadratic` |
| Appendix A Fact 2 (`fact:fact1`, L975–984) | `freeFermionQuartic4`, `fact_free_fermion_four_qubit` |
| Appendix A Fact 3 (`fact:fact2`, L985–989) | `fact_free_fermion_diag_normalized`, `fact_free_fermion_diag_closed`, `isFreeFermionState_project_subset` |
| Appendix A Eq. `(example4)` & Lemma (L931–934, L969–1028) | `haldaneShastryState_four_amplitudes`, `lemma_haldane_shastry_not_free_fermion_four`, `lemma_haldane_shastry_not_free_fermion` |
| Appendix B Sign problem (L1030–1065) | `heisenbergHamiltonian_not_stoquastic`, `heisenbergHamiltonian_local_unitary_not_stoquastic`, `haldaneShastryHamiltonian_not_stoquastic`, `haldaneShastryHamiltonian_local_unitary_not_stoquastic` |
| Appendix C Autocorrelation variance (L1075–1081) | `estimator_variance_eq_autocorrelation` |
| Non-vacuity witnesses | `witness_real_two_qubit_sampling`, `witness_complex_two_qubit_reduction`, `witness_four_qubit_free_fermion` |

## Upstream Libraries Reused

- **Mathlib**: `Matrix.IsHermitian` spectral theorem, `NormedSpace.exp` matrix exponential, `AlternatingMap.eq_smul_basis_det`, `intervalIntegral`, `EuclideanSpace`, `Finset` combinatorics.
- **TauCeti**: `TauCeti.Analysis.Matrix.L2OpNorm`, `TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm` (`Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues`), `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `TauCeti.LinearAlgebra.Matrix.Pauli` (`TauCeti.pauli`, `TauCeti.pauliCoord`, `TauCeti.pauli_pauliCoord`, `TauCeti.trace_pauli_mul_pauli`).
- **Cslib / CslibFrontier**: `Cslib.Quantum.Qubits`, `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliZ`, `Cslib.Quantum.measure`, `Cslib.Probability.PMF`, `Cslib.Probability.PMF.dist`.
- **PaperLib**: `PaperLib.LinearAlgebra.Matrix.Metzler` (`PaperLib.Matrix.IsMetzler`, `PaperLib.Matrix.isMetzler_iff_forall_exp_nonneg`).

## Formalization Notes

1. **Sharp qubit threshold for local-unitary sign-problem removal (`main.tex` L756, L781–782, L1055, `arXiv:2207.07044`)**:
   Section 3 introduces the Haldane-Shastry Hamiltonian for $L \ge 2$ qubits (L756) and states (L781–782) that $U^\dagger H U$ has a sign problem for every product of single-qubit unitaries $U = U_1 \otimes \cdots \otimes U_L$, while Appendix B (L1055) argues this "for a sufficiently large number of qubits $n$" via a finite Clifford-group pigeonhole argument. At $n = L = 2$, however, the single-qubit product unitary $U = I \otimes Y$ transforms $H = J_{0,1}(X_0 X_1 + Y_0 Y_1 + Z_0 Z_1)$ into $J_{0,1}(-X_0 X_1 + Y_0 Y_1 - Z_0 Z_1)$, which is stoquastic (off-diagonal entries $-2 J_{0,1} \le 0$ and $0$). We prove both the compiling $n = 2$ witness (`Papers.arxiv_2207_07044.heisenbergHamiltonian_two_qubit_stoquastic_witness`, `Papers.arxiv_2207_07044.haldaneShastryHamiltonian_two_qubit_stoquastic_witness`) and the sharp optimal theorem for **every** $n \ge 3$ (`Papers.arxiv_2207_07044.heisenbergHamiltonian_local_unitary_not_stoquastic`, `Papers.arxiv_2207_07044.haldaneShastryHamiltonian_local_unitary_not_stoquastic`) directly via $SO(3)$ Pauli-rotation geometry without requiring an unspecified threshold $n_0$.

2. **Explicit precision range in Theorem 2 (`main.tex` L248–260, L726–750, `arXiv:2207.07044`)**:
   Theorem 2 (`Papers.arxiv_2207_07044.theorem_ground_state_sampling`) makes explicit the standard accuracy range $\epsilon \in (0, 1]$ under which the concrete query bound $T \le 12 \epsilon^{-1} n^{2k} \|H\| \gamma^{-1} \log(1 / (\epsilon \pi^*))$ holds with explicit constant $12$ (matching the paper's $O(\epsilon^{-1} n^{2k} \|H\| \gamma^{-1} \log(1 / (\epsilon \pi^*)))$ scaling).

3. **Empirical & cited-background scope in Section 3 (`main.tex` L752–870)**:
   All mathematical statements proved in Section 3 and Appendix C (Haldane-Shastry Hermiticity, strict coupling positivity, sign problem, cyclic translation invariance, Eq. `(eq:md)`, Metropolis-Hastings detailed balance, half-filling transition neighborhood size $(L/2)^2$, and the Appendix C autocorrelation variance formula) are formalized in full. Numerical exact-diagonalization plots, empirical scaling fits (such as $\gamma_F \sim L^{-0.7\dots}$ in Fig. 1), software Monte Carlo runs, and external literature citations quoted without proof for the Haldane-Shastry model (Eqs. `(eq:hsground)`, `(eq:gamcl)`, `(eq:twopoint)`) are outside the formal proof scope of the paper.
