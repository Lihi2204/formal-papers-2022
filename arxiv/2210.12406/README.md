# Deep-Circuit QAOA (`arXiv:2210.12406v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory of *Deep-Circuit QAOA* by Gereon Koßmann, Lennart Binkowski, Lauritz van Luijk, Timo Ziegler, and René Schwonnek (`arXiv:2210.12406v3`, published in *Quantum* **9**, 1882 (2025)). Every definition, lemma, proposition, theorem, corollary, analytical example, and cited controllability/generation prerequisite in the compiled paper is proved from scratch under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms or unproven hypotheses.

## Formalization Notes

While formalizing *Deep-Circuit QAOA* (`arXiv:2210.12406v3`, *Quantum* **9**, 1882 (2025)), we noted one minor normalization discrepancy in an intermediate display formula. It does not affect any main qualitative or asymptotic conclusion of the paper and is documented below alongside the amended definition and compiling counterexample in `Papers.arxiv_2210_12406`.

---

### 1. Traceless Normalization of the Phase-Separator Generator $C$

- **Source location (`arXiv:2210.12406v3`, `main.tex`)**: Section II.1 (following Eq. (6b)) and Section III.1.
- **Source text**: The phase-separator generator is written as $C = H - \mathrm{tr}(H)\mathds{1}$ in order to make $C$ traceless so that $i C \in \mathfrak{su}(2^N)$ and $U_C(\gamma) = e^{-i\gamma C} \in \mathrm{SU}(2^N)$.
- **Note**: On the $N$-qubit Hilbert space $\mathbb{C}^{2^N}$, the identity matrix $\mathds{1}$ has trace $2^N$, so
  $$\mathrm{tr}(H - \mathrm{tr}(H)\mathds{1}) = (1 - 2^N)\,\mathrm{tr}(H),$$
  which is nonzero whenever $N \ge 1$ and $\mathrm{tr}(H) \neq 0$. Consequently $i(H - \mathrm{tr}(H)\mathds{1}) \notin \mathfrak{su}(2^N)$, and $\det e^{-i\gamma(H - \mathrm{tr}(H)\mathds{1})} = e^{-i\gamma(1 - 2^N)\mathrm{tr}(H)}$ is not identically $1$.
- **Resolution in Lean**: `Papers.arxiv_2210_12406.phaseSep` defines $C$ via the canonical traceless projection
  $$C = H - \frac{\mathrm{tr}(H)}{2^N}\mathds{1} = \mathrm{tracelessProj}(H),$$
  satisfying $\mathrm{tr}(C) = 0$ (`trace_phaseSep`), $i C \in \mathfrak{su}(2^N)$ (`I_smul_phaseSep_mem_su`), $U_C(\gamma) \in \mathrm{SU}(2^N)$ (`phaseSepGate`), and generating identical density-matrix evolution (`phaseSepGate_conj_eq_objectiveHam_exp_conj`).
- **Compiling counterexample**: `Papers.arxiv_2210_12406.trace_objectiveHam_sub_trace_smul_one` and `Papers.arxiv_2210_12406.erratum_unnormalized_phaseSep_not_mem_su` (`Papers/arxiv_2210_12406/DeepCircuits.lean`), exhibiting a concrete $N = 1$ objective $f(z) = \mathbf{1}_{z(0)=1}$ for which $i(H - \mathrm{tr}(H)\mathds{1}) \notin \mathfrak{su}(2)$ and $\exp(-i(H - \mathrm{tr}(H)\mathds{1})) \notin \mathrm{SU}(2)$.

## Source & Attribution

- **Title**: *Deep-Circuit QAOA*
- **Author(s)**: Gereon Koßmann, Lennart Binkowski, Lauritz van Luijk, Timo Ziegler, René Schwonnek
- **Copyright**: Copyright © 2025 Gereon Koßmann, Lennart Binkowski, Lauritz van Luijk, Timo Ziegler, René Schwonnek (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.12406 (`arXiv:2210.12406v3`); DOI: https://doi.org/10.22331/q-2025-10-13-1882; Quantum 9, 1882 (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Formalized version**: `arXiv:2210.12406v3` (`main.tex`, latest version on arXiv).
- **Axiomatic foundation**: 100% under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero external axioms or open-conjecture hypotheses are assumed. Both external control-theoretic results cited in Section III.2 — Altafini's two-generator controllability criterion (*J. Math. Phys.* **43**, 2051–2062 (2002), Theorem 2) and finite-product generation of $\mathrm{SU}(n)$ from Lie-generating one-parameter subgroups (Agrachev and Sachkov, *Control Theory from the Geometric Viewpoint*, Springer, 2004, Theorem 3.4) — are proved in full in `PaperLib.Algebra.Lie.UnitaryGeneration` and `PaperLib.Analysis.Matrix.SpecialUnitaryExp`.
- **Empirical simulations (Section V)**: Sections II–IV, the proof of Theorem 1 in Section III.2, and the mathematical properties of the examples and pattern/random local-search algorithm in Sections V.1–V.2 (QUBO and marked-item objectives, well-definedness, density-matrix and accessible-state invariance, monotone objective descent, and Schatten-$1$ / operator-norm step-size bounds) are formalized completely. The empirical floating-point simulation plots and qualitative numerical observations in Sections V.3–V.6 are outside theorem scope.
- **Minor statement notes**: The traceless normalization of $C$ ($H - 2^{-N}\mathrm{tr}(H)\mathbf{1}$ vs. $H - \mathrm{tr}(H)\mathbf{1}$) in `arXiv:2210.12406v3` (`main.tex`) is documented with a self-contained counterexample in `## Formalization Notes`.

## Module Structure

All paper declarations reside in `namespace Papers.arxiv_2210_12406` and are exported by [`Papers/arxiv_2210_12406.lean`](Papers/arxiv_2210_12406/):

| Module | Contents & Source Sections |
|:--- |:--- |
| [`Basic.lean`](Papers/arxiv_2210_12406/Basic.lean) | Sections II, III.2, and IV setup: bit strings `BitString N := Fin N → Bool`, rank-one projectors `pureStateMatrix` and `IsPureState` (`isPureState_iff_isDensityMatrix_and_mul_self`), computational basis states `compBasisState` (built on `QuantumInformation.ket`) and uniform superposition `plusState`, diagonal Hamiltonian `objectiveHam`, traceless phase separator `phaseSep`, linear expectation functional `objectiveFun`, Rayleigh–Ritz bounds (`minObjValue_le_objectiveFun`, `objectiveFun_le_maxObjValue`), `IsEigenstate`, `IsGroundState`, `IsSevering`, Pauli-$X$ mixer `mixerHam` (unique ground state `plusVec_isUniqueGroundState_mixerHam` via `SimpleGraph.connected_hypercubeGraph`, exact norm `l2OpNorm_mixerHam`), and Hermitian Schatten-$1$/operator-norm duality (`isGreatest_re_trace_mul_hermitian_unitBall`, `isLeast_re_trace_mul_hermitian_unitBall`). |
| [`Circuits.lean`](Papers/arxiv_2210_12406/Circuits.lean) | Sections II.1 & III.1 circuits and groups: basic gates `mixerGate` and `phaseSepGate` in `Matrix.specialUnitaryGroup (BitString N) ℂ`, conjugation action `stateAction` (`phaseSepGate_conj_eq_objectiveHam_exp_conj`, `objectiveFun_phaseSepGate_conj`, `stateAction_mixerGate_add_pi`), fixed-depth circuits `qaoaCircuit`, `fixedDepthCircuit`, and `fixedDepthCircuits`, finite-depth subgroup `finiteDepthGroup` (`coe_finiteDepthGroup_eq_iUnion_fixedDepthCircuits`), compact asymptotic group `asymptoticGroup` (`coe_asymptoticGroup_eq_closure_iUnion`), and Lie subalgebras `generatedLieAlgebra` and `asymptoticLieAlgebra`. |
| [`Landscape.lean`](Papers/arxiv_2210_12406/Landscape.lean) | Sections III.1 & III.4 state-space geometry and calculus: accessible-state orbit `accessibleStates`, compactness and quotient homeomorphism `accessibleStatesHomeomorphQuotient` ($G / N \cong \Omega$), $\mathrm{SU}(2^N)$-transitivity on pure states (`exists_specialUnitary_stateAction_eq`), $n$-th directional derivatives `dirDeriv` (`dirDeriv_one_eq_re_trace_comm`, `dirDeriv_two_eq_re_trace_double_comm`, `dirDeriv_eq_zero_of_commute`, `dirDeriv_two_pureState_of_eigenvector`), `IsCriticalPoint`, `IsLocalMinOnAccessible`, `IsGlobalMinOnAccessible`, `IsSaddlePoint`, and Corollary `ExtremumCharacterization` (`isLocalMinOnAccessible_implies_critical_and_secondDeriv_nonneg`). |
| [`Asymptotic.lean`](Papers/arxiv_2210_12406/Asymptotic.lean) | Sections III.2–III.4: `IsUniversal` and four-way equivalence (`isUniversal_iff_asymptoticLieAlgebra_eq_su`, `isUniversal_iff_generatedLieAlgebra_eq_su`, `isUniversal_iff_finiteDepthGroup_eq_top`), Theorem `UniversalGates` (`isUniversal_of_isSevering`, `isOpen_setOf_asymptoticLieAlgebra_eq_su`, `dense_setOf_asymptoticLieAlgebra_eq_su`, `volume_compl_setOf_asymptoticLieAlgebra_eq_su_eq_zero`), finite-depth ground-state reachability (`exists_qaoaCircuit_groundState_of_isUniversal`), Proposition `EigenstatesAreCriticalPoints` (`isCriticalPoint_iff_isEigenstate_of_isUniversal`), Corollary `ComputationalBasisStatesAreCriticalPoints` (`isCriticalPoint_iff_exists_compBasisState_of_isSevering`), Proposition `LocalMinimumIsGlobal` (`isLocalMinOnAccessible_iff_isGroundState_of_isUniversal`, `isLocalMinOnAccessible_iff_isGlobalMinOnAccessible_of_isUniversal`), saddle-point and strict-descent theorems, Corollary `IsolatedGlobalMinimum` (`existsUnique_localAndGlobalMin_of_isSevering`), and a concrete two-qubit severing witness (`severingWitnessTwo`). |
| [`DeepCircuits.lean`](Papers/arxiv_2210_12406/DeepCircuits.lean) | Sections IV & V.1–V.2: mixer derivative operators `firstDerivOpB` and `secondDerivOpB`, trough set `troughSet` (`localMin_mixerFlow_deriv_eq_zero_and_secondDeriv_nonneg`), constant Schatten-$1$ distance along phase-separator trajectories (`schattenNorm_one_phaseSepGate_conj_sub_of_isEigenstate`), neighbor-difference average `neighborDiffAvg` (`dirDeriv_two_compBasisState`, `dirDeriv_two_compBasisState_eq_two_mul_N_mul_mu`), norm estimate `l2OpNorm_secondDerivOpB_le` ($\|F_2^B\|_\infty \le 4 N^2 \|C\|_\infty$), exact trace-ball infimum `isLeast_dirDeriv_two_on_traceBall`, valley radius bounds (`dirDeriv_two_pos_of_schattenNorm_one_lt_exact`, `dirDeriv_two_pos_of_schattenNorm_one_lt_normC`, `dirDeriv_two_pos_of_schattenNorm_one_lt_normMu`), affine scale invariance (`normNeighborDiffAvg_affine`), $\mu$-$f$ diagram `muFSet`, QUBO and marked-item objectives (`quboObj`, `markedObj`, `neighborDiffAvg_markedObj_pos_iff`), local-search descent and step-size bounds (`localSearchStep`, `objectiveFun_localSearchStep_le_self`, `schattenNorm_one_stateAction_sub_le`), and phase-separator normalization counterexample. |

### Supporting General Modules in `PaperLib`

- `PaperLib.Algebra.Lie.UnitaryGeneration`: standard real generators of $\mathfrak{su}(V)$, simplicity of $\mathfrak{su}(V)$ (`LieAlgebra.Unitary.lieIdeal_su_eq_bot_or_top`), Altafini's two-generator criterion (`LieAlgebra.Unitary.lieSpan_diag_symm_eq_su`), and openness, density, and Lebesgue-null complement of generating diagonal spectra.
- `PaperLib.Analysis.Matrix.SpecialUnitaryExp`: exponential map `Matrix.expSU : su(V) → SU(V)` and its surjectivity, Lie–Trotter product formula, closed-subgroup Lie algebras `Matrix.specialUnitaryLieAlgebra`, and finite-product subgroup generation of $\mathrm{SU}(V)$ (`Matrix.oneParamSubgroupClosure_eq_top_of_lieSpan_eq_su`).
