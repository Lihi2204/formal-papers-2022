# Follow the Math!: The Mathematics of Quantum Mechanics as the Mathematics of Set Partitions Linearized to (Hilbert) Vector Spaces

Lean 4 formalization of David Ellerman, *"Follow the Math!: The mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert) vector spaces"* (`arXiv:2208.00384v1`, *Foundations of Physics* 52, 2022, DOI: `10.1007/s10701-022-00608-3`).

## Formalization Notes

The notes below record mathematical discrepancies identified during the Lean 4 formalization of David Ellerman, *"Follow the Math!: The mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert) vector spaces"* (`arXiv:2208.00384v1`, `FollowTheMathPaper2.tex`).

### 1. Section 7.1, Proposition 1 (`FollowTheMathPaper2.tex`, lines 1197–1217)

#### Statement in Source

Proposition 1 states that for two Hermitian (self-adjoint) operators $F$ and $G$ on a finite-dimensional inner product space $V$, the simultaneous eigenspace $\mathcal{SE} = \bigoplus_{\lambda, \mu} (V_\lambda \cap W_\mu)$ of $F$ and $G$ equals the kernel $\ker([F, G])$ of their commutator $[F, G] = FG - GF$.

#### Note

In the proof of Proposition 1, the operators $F$ and $G$ are restricted to $\ker([F, G])$ to conclude that $[F, G] = 0$ on $\ker([F, G])$. However, $\ker([F, G])$ need not be invariant under $F$ or $G$: a vector $v$ may satisfy $FGv = GFv$ without $F$ and $G$ preserving $\ker([F, G])$.

#### Counterexample (`simulEigenSubspace_ne_ker_commutator_counterexample`)

In `Papers/arxiv_2208_00384/Linearization.lean`, take $V = \mathbb{R}^3$ (`EuclideanSpace ℝ (Fin 3)`) with the standard inner product, and define the symmetric (self-adjoint) linear operators

$$F(x_0, x_1, x_2) = (x_1, x_0 + x_2, x_1), \qquad G(x_0, x_1, x_2) = (x_0, 0, -x_2).$$

Then:
1. Both $F$ and $G$ are symmetric (`LinearMap.IsSymmetric F` and `LinearMap.IsSymmetric G`).
2. The nonzero vector $w = (1, 0, 1)$ satisfies $F(G(w)) = F(1, 0, -1) = (0, 0, 0) = G(0, 2, 0) = G(F(w))$, so $w \in \ker([F, G])$.
3. Every simultaneous eigenvector $v$ of $F$ and $G$ satisfies $v = 0$, so $\mathcal{SE}(F, G) = \{0\} \neq \ker([F, G])$.

#### Amended Statement (`simulEigenSubspace_eq_ker_commutator`)

In `Papers/arxiv_2208_00384/Linearization.lean`, Proposition 1 holds when $\ker([F, G])$ is invariant under both $F$ and $G$ (namely, $F(\ker([F, G])) \subseteq \ker([F, G])$ and $G(\ker([F, G])) \subseteq \ker([F, G])$).

## Source & Attribution

- **Title**: Follow the Math!: The mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert) vector spaces
- **Author**: David Ellerman
- **Copyright**: Copyright (c) 2022 David Ellerman
- **Source**: <https://arxiv.org/abs/2208.00384> (`arXiv:2208.00384v1`), DOI: <https://doi.org/10.1007/s10701-022-00608-3>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications**: Mathematical definitions, statements, and proofs translated and formalized in Lean 4 inside `namespace Papers.arxiv_2208_00384`. No endorsement by the original author is implied.

## Scope

All formalized declarations in `Papers/arxiv_2208_00384.lean` and `Papers/arxiv_2208_00384/*.lean` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Sections 2 through 7.6 (including Tables 1–11, Figures 1, 4–6, and 8–10, Theorem 1, the Set and Quantum Measuring Measurement Theorems, Propositions 1 and 2, Feynman's distinguishability/indistinguishability rule, Fermi–Dirac/Bose–Einstein/Maxwell–Boltzmann statistics, and group representation orbit decompositions) are formalized. Sections 1 and 8 are narrative introduction and conclusion without standalone formal theorems.
- In Section 7.1, Proposition 1 (`simulEigenSubspace_eq_ker_commutator`) requires the subspace `ker([F, G])` to be invariant under `F` and `G`; an explicit 3-dimensional symmetric counterexample without invariance (`simulEigenSubspace_ne_ker_commutator_counterexample`) is documented in `## Formalization Notes`.

## Module Overview

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Entrypoint | `Papers/arxiv_2208_00384.lean` | Re-exports all eight paper modules |
| Sections 2–3 (Tables 1–2, Figs. 1, 4, 6) | `Papers/arxiv_2208_00384/Partitions.lean` | Indit/dit sets, partition lattice, inverse-image partitions, partition meet (`partitionMeet`), Bell numbers `B(3) = 5` and `B(4) = 15`, non-distributive lattice examples |
| Section 4 (Table 3, Fig. 5) | `Papers/arxiv_2208_00384/LogicalEntropy.lean` | Logical entropy `h(π)`, `1 - ∑ p(B)^2`, monotonicity, joint/conditional logical entropy, mutual logical information `m(π, σ)`, Venn identities |
| Section 5 (Theorem 1, Fig. 6) | `Papers/arxiv_2208_00384/ClassicalDensityMatrix.lean` | Classical partition density matrix `ρ(π)`, `h(π) = 1 - tr(ρ(π)^2)`, classical Lüders mixture `ρ̂(π)`, Set Measuring Measurement Theorem, complete partition sets |
| Sections 6 & 7.1 (Tables 4–8, Prop. 1) | `Papers/arxiv_2208_00384/Linearization.lean` | Subset subspaces, diagonalizable attribute operators, projection operators, tensor products, Proposition 1 (`simulEigenSubspace_eq_ker_commutator`) and counterexample, `ZMod 2` conjugate bases, CSCOs |
| Sections 7.2–7.3 | `Papers/arxiv_2208_00384/QuantumProcesses.lean` | Unitary inner-product preservation, one-parameter unitary group `exp(i t H)`, Feynman's distinguishability vs. indistinguishability measurement rule, two-branch interference |
| Section 7.4 (Figs. 8–10) | `Papers/arxiv_2208_00384/QuantumStatistics.lean` | Fermi–Dirac, Bose–Einstein, and Maxwell–Boltzmann state spaces, slot-creation recursion, exterior and symmetric power dimensions, two-coin probabilities |
| Section 7.5 (Tables 9–10, Prop. 2) | `Papers/arxiv_2208_00384/QuantumLogicalEntropy.lean` | Qudit sets, quantum logical entropy `h(ρ) = 1 - tr(ρ^2)`, observable entropy `h(F:ρ)`, joint/conditional/mutual quantum logical entropy, Proposition 2, Quantum Measuring Measurement Theorem, spin-1/2 example |
| Section 7.6 (Table 11) | `Papers/arxiv_2208_00384/GroupRepresentations.lean` | Set representations, orbit partitions, commuting attributes, Schur's lemma (`schur_scalar_of_isSimpleSubrepresentation`), Klein four-group Cayley space decomposition |
