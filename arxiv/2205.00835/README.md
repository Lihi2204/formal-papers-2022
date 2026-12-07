# $\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields (`arXiv:2205.00835v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Tohru Koma's paper *$\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`).

## Formalization Notes

The notes below record minor source discrepancies identified during the Lean 4 formalization of Tohru Koma, *$\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields* (`arXiv:2205.00835v1`, `main.tex`). Both discrepancies are locally repairable and all downstream claims—including Theorem 5.1, ground-state energy minimization, and the Section 6 correlation identities—are proved in full under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Degenerate periodic lattice $L = 1$ bond multiplicity (Sections 2, 3, and 5)

- **Compiled source**: Section 2 defines $\Lambda := \{-L+1, \dots, L\}^d$ (Equation (2.1)) for any positive integer $L \ge 1$ with periodic boundary conditions of period $2L$ ($x^{(i)} = L+1 \equiv -L+1$), and defines $H_{\rm hop}^{(\Lambda)}(A)$ (Equation (2.4)) and $H_{\rm int}^{(\Lambda)}(A)$ (Equation (2.5)) as sums over unordered nearest-neighbor bonds $\{x, y\} \subset \Lambda$ with $|x - y| = 1$. Section 3 (Equation (3.13)) then expresses $H_{\rm hop}^{(\Lambda)}(A)$ as a sum over all directed steps $(x, i) \in \Lambda \times \{1, \dots, d\}$, and Section 5 (Equation (5.4)) rewrites $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$ in the same directed sum form.
- **Note**: When $L = 1$, each coordinate axis has period $2L = 2$, so $x + e_i = x - e_i$. Consequently, the two opposite directed steps $(x, i)$ and $(x + e_i, i)$ determine the same unordered bond $\{x, x + e_i\}$, so summing over all $(x, i) \in \Lambda \times \{1, \dots, d\}$ traverses every unordered nearest-neighbor bond twice rather than once. (Note also that the on-site correction $-\frac{dg}{2}\sum_{x\in\Lambda}\{[\Gamma_x^{(1)}]^2 - [\Gamma_x^{(2)}]^2\}$ in Equation (5.4) vanishes identically because $(\Gamma_x^{(1)})^2 = (\Gamma_x^{(2)})^2$, proved in `Papers.arxiv_2205_00835.majoranaPairOp1_sq_eq_majoranaPairOp2_sq`.)
- **Formal counterexamples and exact $L = 1$ identities**:
  - `Papers.arxiv_2205_00835.exists_L_eq_one_barHopHamiltonian_ne_hopHamiltonian` (`PiFlux.lean`): constructs an explicit classical gauge field at $L = 1, d = 3, \kappa = 1$ satisfying $e^{i A_{x, x+e_i}} = i (-1)^{\theta_i(x)}$ everywhere ($\tilde{A} = 0$) for which $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(0) = 2 H_{\mathrm{hop}}^{(\Lambda)}(A) \neq H_{\mathrm{hop}}^{(\Lambda)}(A)$, and proves that no gauge field satisfying the phase relation makes $H_{\mathrm{hop}}^{(\Lambda)}(A) = \bar{H}_{\mathrm{hop}}^{(\Lambda)}(0)$.
  - `Papers.arxiv_2205_00835.barHopHamiltonian_one_eq_two_smul_hopHamiltonian` (`PiFlux.lean`): proves $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A}) = 2 H_{\mathrm{hop}}^{(\Lambda)}(A)$ at $L = 1$ for every $d$, $\kappa$, and compatible pair $(A, \tilde{A})$.
  - `Papers.arxiv_2205_00835.barIntHamiltonian_one_eq_half_sum_intDirMajoranaStep` (`RealReflection.lean`): proves the exact $1/2$ bond-multiplicity factor at $L = 1$ in the Majorana-pair rewrite of $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$.
- **Repair in formalization**:
  - The Section 2 to Section 3 $\pi$-flux transformation identities (`intHamiltonian_piFluxGauge`, `hopHamiltonian_piFluxGauge`, `fullHamiltonian_piFluxGauge` in `PiFlux.lean`) and the original-gauge energy minimization theorem (`minEigenvalue_fullHamiltonian_piFluxGauge_le` in `MainTheorem.lean`) carry the sharp hypothesis `2 ≤ L`.
  - For the Section 3–6 Hamiltonians $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$ and $\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$, Theorem 5.1 (`partitionFun_le_zero`), Equation (5.63) (`acuteHamiltonian_sq_le_reflect`), Equation (5.64) (`gibbsTrace_acuteHamiltonian_le_zero`), ground-state energy minimization (`minEigenvalue_barFullHamiltonian_zero_le`), and all Section 6 correlation identities hold for every $L \ge 1$ (`[NeZero L]`), with `graveHamiltonian` incorporating the exact $g/2$ factor when $L = 1$.

### 2. Orientation sign in reflected gauge field $\tilde{A}^-$ (Section 5, Equation (5.57))

- **Compiled source**: Section 5 states $\vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A})) = \vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A}^-)) = \grave{H}_+^{(\Lambda)}(\tilde{A}^-)$, defining $\tilde{A}_{x,y}^- := \tilde{A}_{x,y}$ on $\Lambda_-$, $\tilde{A}_{y,y+e_i}^- := \tilde{A}_{\vartheta(y),\vartheta(y+e_i)}$ for $y \in \Lambda_+$, $i = 2, \dots, d$, and
  $$\tilde{A}_{y,y+e_1}^- := \tilde{A}_{\vartheta(y+e_1),\vartheta(y)} \quad \text{for } \{y, y+e_1\} \subset \Lambda_+$$
  in Equation (5.57) (`main.tex:812`).
- **Note**: In the preceding reflection calculation for $\vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A}))$, reordering $a_{\vartheta(x),\sigma}^\dagger a_{\vartheta(x+e_1),\sigma}^\dagger = -a_{\vartheta(x+e_1),\sigma}^\dagger a_{\vartheta(x),\sigma}^\dagger$ flips the overall sign (cancelling the sign from $-i\kappa$), leaving the phase exponent $i \upsilon_\sigma(\vartheta(x)) \tilde{A}_{x,x+e_1} = -i \upsilon_\sigma(x) \tilde{A}_{x,x+e_1}$. Substituting $y = \vartheta(x + e_1)$ gives $\vartheta(y) = x + e_1$, $\vartheta(y + e_1) = x$, and $\upsilon_\sigma(y) = -\upsilon_\sigma(\vartheta(y)) = +\upsilon_\sigma(x)$, so matching $\grave{H}_+^{(\Lambda)}(\tilde{A}^-)$ requires the orientation-preserving assignment
  $$\tilde{A}_{y,y+e_1}^- = \tilde{A}_{\vartheta(y),\vartheta(y+e_1)} = -\tilde{A}_{\vartheta(y+e_1),\vartheta(y)},$$
  rather than the reversed index order in Equation (5.57).
- **Formal counterexample**:
  - `Papers.arxiv_2205_00835.exists_eq_552_literal_counterexample` (`RealReflectionBound.lean`): proves that for every $L \ge 2$, $d \ge 1$, $\kappa \neq 0$, and $g \in \mathbb{R}$, there exists a classical gauge field $\tilde{A}$ such that $\vartheta(\grave{H}_-^{(\Lambda)}(\tilde{A})) \neq \grave{H}_+^{(\Lambda)}(\tilde{A}_{\mathrm{lit}}^-)$ for the literal Equation (5.57) definition `literalEq552LeftGaugeField`.
- **Repair in formalization**:
  - `reflectLeftGaugeField` and `reflectRightGaugeField` (`RealReflectionBound.lean`) use the orientation-preserving reflection $\tilde{A}_{\vartheta(u),\vartheta(v)}$ uniformly on all reflected half-lattice bonds, establishing `realReflection_graveLeftHamiltonian`, `realReflection_graveRightHamiltonian`, Equation (5.63) (`acuteHamiltonian_sq_le_reflect`), and all downstream theorems in `MainTheorem.lean`.

## Source & Attribution

- **Title**: *$\pi$ Flux Phase and Superconductivity for Lattice Fermions Coupled to Classical Gauge Fields*
- **Author(s)**: Tohru Koma
- **Copyright**: Copyright © 2022 Tohru Koma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.00835 (`arXiv:2205.00835v1`); arXiv math-ph (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate constructions, reflection-positivity inequalities, partition-function bounds, ground-state energy minimization results, and gauge-averaged correlation identities of `arXiv:2205.00835v1` are formalized inside `namespace Papers.arxiv_2205_00835` with zero `sorry`s and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axioms.

- **Section 2 $\to$ Section 3 gauge transformation ($L \ge 2$) and $L = 1$ bond multiplicity**: When $L = 1$, the periodic lattice $\Lambda$ has period $2L = 2$, so directed steps double-count unordered nearest-neighbor bonds. The identities rewriting $H_{\mathrm{hop}}^{(\Lambda)}(A)$, $H_{\mathrm{int}}^{(\Lambda)}(A)$, and $H^{(\Lambda)}(A)$ into $\bar{H}_{\mathrm{hop}}^{(\Lambda)}(\tilde{A})$, $\bar{H}_{\mathrm{int}}^{(\Lambda)}(\tilde{A})$, and $\bar{H}^{(\Lambda)}(\tilde{A})$ are proved under the sharp condition $2 \le L$, accompanied by an explicit $L = 1$ counterexample and exact $2$-factor / $1/2$-factor theorems. Theorem 5.1 (`partitionFun_le_zero`) and all Section 4–6 results for $\bar{H}^{(\Lambda)}(\tilde{A})$ hold for all $L \ge 1$.
- **Equation (5.57) reflection orientation**: The reflected gauge fields $\tilde{A}^\pm$ are formalized with the orientation-preserving sign on axis-$0$ bonds in $\Lambda_\pm$, together with a formal counterexample to the literal unflipped Equation (5.57) index order; see `## Formalization Notes` for details on both source discrepancies.
- **Section 6.1 background citation**: Section 6.1 recalls the infinite-volume superconducting long-range order and Nambu–Goldstone mode at $\tilde{A} = 0$, $d \ge 3$ proved in the author's earlier paper `[Koma4]` (`arXiv:2201.13135`); all new finite-volume ground-state convergence, gauge-averaging vanishing, and gauge-invariant string correlation proofs of Section 6.2 are proved here under standard Lean axioms.

## Module Map

Root umbrella: [`Papers/arxiv_2205_00835.lean`](Papers/arxiv_2205_00835/) (`Papers.arxiv_2205_00835`).

1. [`Lattice.lean`](Papers/arxiv_2205_00835/Lattice.lean): spin degrees of freedom (`Spin`), periodic hypercubic lattice $\Lambda = \{-L+1,\dots,L\}^d$ (`Site`, `zmodCoord`), odd sublattice (`IsOddSite`, `sublatticeSign`), unordered nearest-neighbor bonds (`nearestNeighborBonds`), unit square plaquettes (`Plaquette`, `plaquetteFlux`), classical gauge fields (`GaugeField`), and $\theta_i(x)$ (`thetaPhase`).
2. [`Defs.lean`](Papers/arxiv_2205_00835/Defs.lean): fermionic Fock space operators (`createOp`, `annihilateOp`, `numberOp`, `cooperPairOp`, `majoranaPairOp1`, `majoranaPairOp2`) built on `TauCeti`'s exterior algebra creation/contraction operators, Section 2/3/5 Hamiltonians (`hopHamiltonian`, `intHamiltonian`, `fullHamiltonian`, `barHopHamiltonian`, `barIntHamiltonian`, `barFullHamiltonian`, `acuteHamiltonian`), and Gibbs trace / partition function (`gibbsTrace`, `partitionFun`).
3. [`PiFlux.lean`](Papers/arxiv_2205_00835/PiFlux.lean): Section 3 $\pi$-flux gauge variable change (`piFluxGauge`), discrete curl modulo $2$, plaquette flux shift (`cos_plaquetteFlux_piFluxGauge`), Hamiltonian transformations for $L \ge 2$ (`hopHamiltonian_piFluxGauge`, `intHamiltonian_piFluxGauge`, `fullHamiltonian_piFluxGauge`), and the $L = 1$ bond-multiplicity counterexample (`exists_L_eq_one_barHopHamiltonian_ne_hopHamiltonian`).
4. [`FermionReflection.lean`](Papers/arxiv_2205_00835/FermionReflection.lean): fermionic parity grading, mode-permutation unitaries, anti-linear Jaffe–Pedrocchi reflection automorphism (`fockReflection`), mode-subalgebra reflection positivity (`trace_mul_fockReflection_self_nonneg`) and Schwarz inequality, Euler–Trotter product formula (`tendsto_euler_trotter_pow`), and bipartite reflection trace bound (`norm_trace_exp_sq_le_of_fermion_reflection`).
5. [`SpinReflection.lean`](Papers/arxiv_2205_00835/SpinReflection.lean): Section 4 spin-space reflection $\vartheta_{\mathrm{spin}}$, odd-sublattice $\pi/2$ unitary $U_{\mathrm{odd},\pi/2}^{(\Lambda)}$, and the spin-reflection bound Equation (4.20) (`partitionFun_sq_le_acuteHamiltonian`).
6. [`RealReflection.lean`](Papers/arxiv_2205_00835/RealReflection.lean): Section 5 real-space reflection $\vartheta$, Majorana-pair rewrite of $\bar{H}_{\mathrm{int}}^{(\Lambda)}(0)$, unitary $\tilde{U}_1^{(\Lambda)}$ (`tildeU1Unitary`), and half-lattice decomposition `graveHamiltonian_decomp`.
7. [`RealReflectionBound.lean`](Papers/arxiv_2205_00835/RealReflectionBound.lean): reflected gauge fields `reflectLeftGaugeField` ($\tilde{A}^-$) and `reflectRightGaugeField` ($\tilde{A}^+$), boundary-crossing decompositions, Equation (5.63) (`acuteHamiltonian_sq_le_reflect`), and the Equation (5.57) counterexample (`exists_eq_552_literal_counterexample`).
8. [`LatticeSymmetry.lean`](Papers/arxiv_2205_00835/LatticeSymmetry.lean): axis-$0$ shift and coordinate-exchange invariance of $\mathrm{Tr}\,\exp(-\beta \acute{H}^{(\Lambda)}(\tilde{A}))$, $2\pi$-wrapping (`wrapGauge`), and compactness existence of a maximizer (`exists_gaugeField_maximizes_acute_gibbsTrace`).
9. [`GaugeCorrelations.lean`](Papers/arxiv_2205_00835/GaugeCorrelations.lean): Section 6 $\beta \to \infty$ ground-state expectation limit (`tendsto_thermalExpectation_atTop`), fermion-number conservation (`groundStateExpectation_majoranaPairOp1_mul_eq_two_re`), pure-gauge averaging (`gaugeAvgGroundStateExpectation`), vanishing off-site Cooper correlations (`gaugeAvgGroundStateExpectation_cooperPair_eq_zero`), and gauge-invariant string Cooper correlations (`gaugeAvgGroundStateExpectation_stringCooperPair`).
10. [`MainTheorem.lean`](Papers/arxiv_2205_00835/MainTheorem.lean): Dyson–Lieb–Simon zero-bond maximizer bound Equation (5.64) (`gibbsTrace_acuteHamiltonian_le_zero`), Theorem 5.1 (`partitionFun_le_zero`), ground-state energy minimization (`minEigenvalue_fermionHamiltonian_zero_le`, `minEigenvalue_barFullHamiltonian_zero_le`, `minEigenvalue_fullHamiltonian_piFluxGauge_le`), pure-gauge energy degeneracy (`minEigenvalue_barFullHamiltonian_pureGauge`), on-site Cooper correlation invariance (`gaugeAvgGroundStateExpectation_cooperPair_self`), and joint non-vacuity witness (`maintheorem_nonvacuous`).

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2205_00835
lake exe axioms --module Papers.arxiv_2205_00835
```
