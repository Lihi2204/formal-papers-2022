# Follow the Math!: The Mathematics of Quantum Mechanics as the Mathematics of Set Partitions Linearized to (Hilbert) Vector Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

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

In `Papers/arxiv_2208_00384/Linearization.lean`, Proposition 1 holds if and only if $\ker([F, G])$ is invariant under both $F$ and $G$ (namely, $F(\ker([F, G])) \subseteq \ker([F, G])$ and $G(\ker([F, G])) \subseteq \ker([F, G])$, formalized in `simulEigenSubspace_eq_ker_commutator` and `simulEigenSubspace_eq_ker_commutator_iff`). The counterexample also holds over $\mathbb{C}$ on `EuclideanSpace ℂ (Fin 3)` (`simulEigenSubspace_ne_ker_commutator_counterexample_complex`), and the full-space commutativity equivalence $\mathcal{SE} = V \iff [F, G] = 0$ holds unconditionally (`simulEigenSubspace_eq_top_iff_commute`).

### 2. Section 7.1, Complete Sets of Commuting Observables (`FollowTheMathPaper2.tex`, lines 1342–1346)

In `Papers/arxiv_2208_00384/Linearization.lean`, `IsCSCO` defines a Complete Set of Commuting Observables as a pairwise commuting family `F : ι → Module.End 𝕜 V` whose joint eigenspaces span `V` (`⨆ lam, jointEigenspace F lam = ⊤`, matching the paper's setting in which observables admit direct-sum decompositions of `V` into eigenspaces) and whose nonzero joint eigenspaces are 1-dimensional. Over a finite-dimensional inner product space (`RCLike 𝕜`), pairwise commuting self-adjoint observables satisfy the spanning condition automatically (`iSup_jointEigenspace_eq_top_of_isSymmetric`, `isCSCO_iff_of_isSymmetric`), whereas non-diagonalizable commuting operators fail `IsCSCO` (`not_isCSCO_nilpotent_jordan`).

### 3. Section 7.6, Schur's Lemma, vector space case (`FollowTheMathPaper2.tex`, lines 2543–2544)

Section 7.6 states that a commuting operator $F$ restricted ($F\upharpoonright$) to an irreducible subspace $W \subseteq V$ is a constant operator. Interpreting $F\upharpoonright_W$ as an endomorphism $W \to W$ implicitly requires $W$ to be $F$-invariant (`∀ v ∈ W, F v ∈ W`): when $W$ occurs with multiplicity $> 1$ in $V$, an ambient operator $F : V \to V$ commuting with the group representation need not map $W$ into $W$ or act as a scalar on $W$ (witnessed by `schur_scalar_subrepresentation_counterexample` in `Papers/arxiv_2208_00384/GroupRepresentations.lean`). Both the intrinsic irreducible-representation statement for `F : W →ₗ[k] W` without a separate invariance hypothesis (`schur_scalar_of_isIrreducible`) and the `F`-invariant subrepresentation statement (`schur_scalar_of_isSimpleSubrepresentation`) are formalized.

## Source & Attribution

- **Title**: Follow the Math!: The mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert) vector spaces
- **Author**: David Ellerman
- **Copyright**: Copyright (c) 2022 David Ellerman
- **Source**: <https://arxiv.org/abs/2208.00384> (`arXiv:2208.00384v1`), DOI: <https://doi.org/10.1007/s10701-022-00608-3>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties.
- **Modifications**: Mathematical definitions, statements, and proofs translated and formalized in Lean 4 inside `namespace Papers.arxiv_2208_00384`. No endorsement by the original author is implied.

## Scope

All formalized declarations in `Papers/arxiv_2208_00384/*.lean` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- Sections 2 through 7.6 (including Tables 1–11, Figures 1, 4–6, and 8–10, Theorem 1, the Set and Quantum Measuring Measurement Theorems, Propositions 1 and 2, Feynman's distinguishability/indistinguishability rule, Fermi–Dirac/Bose–Einstein/Maxwell–Boltzmann statistics, and group representation orbit decompositions) are formalized. Sections 1 and 8 are narrative introduction and conclusion without standalone formal theorems.
- Minor formalization notes for Section 7.1 (Proposition 1 and CSCOs) and Section 7.6 (Schur's Lemma) are documented in `## Formalization Notes`.

## Module Overview

| Paper Section | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Sections 2–3 (Tables 1–2, Figs. 1, 4, 6) | `Papers/arxiv_2208_00384/Partitions.lean` | Indit/dit sets, partition lattice, inverse-image partitions, partition meet (`partitionMeet`), Bell numbers `B(3) = 5` and `B(4) = 15`, non-distributive lattice examples |
| Section 4 (Table 3, Fig. 5) | `Papers/arxiv_2208_00384/LogicalEntropy.lean` | Logical entropy `h(π)`, `1 - ∑ p(B)^2`, monotonicity, joint/conditional logical entropy, mutual logical information `m(π, σ)`, Venn identities |
| Section 5 (Theorem 1, Fig. 6) | `Papers/arxiv_2208_00384/ClassicalDensityMatrix.lean` | Classical partition density matrix `ρ(π)`, `h(π) = 1 - tr(ρ(π)^2)`, classical Lüders mixture `ρ̂(π)`, Set Measuring Measurement Theorem, complete partition sets |
| Sections 6 & 7.1 (Tables 4–8, Prop. 1) | `Papers/arxiv_2208_00384/Linearization.lean` | Subset subspaces, diagonalizable attribute operators, projection operators, tensor products, Proposition 1 (`simulEigenSubspace_eq_ker_commutator`) and counterexamples, `ZMod 2` conjugate bases, CSCOs |
| Sections 7.2–7.3 | `Papers/arxiv_2208_00384/QuantumProcesses.lean` | Unitary inner-product preservation, one-parameter unitary group `exp(i t H)`, Feynman's distinguishability vs. indistinguishability measurement rule, two-branch interference |
| Section 7.4 (Figs. 8–10) | `Papers/arxiv_2208_00384/QuantumStatistics.lean` | Fermi–Dirac, Bose–Einstein, and Maxwell–Boltzmann state spaces, slot-creation recursion, exterior and symmetric power dimensions, two-coin probabilities |
| Section 7.5 (Tables 9–10, Prop. 2) | `Papers/arxiv_2208_00384/QuantumLogicalEntropy.lean` | Qudit sets, quantum logical entropy `h(ρ) = 1 - tr(ρ^2)`, observable entropy `h(F:ρ)`, joint/conditional/mutual quantum logical entropy, Proposition 2, Quantum Measuring Measurement Theorem, spin-1/2 example |
| Section 7.6 (Table 11) | `Papers/arxiv_2208_00384/GroupRepresentations.lean` | Set representations, orbit partitions, commuting attributes, Schur's lemma (`schur_scalar_of_isIrreducible`, `schur_scalar_of_isSimpleSubrepresentation`) and counterexample, Klein four-group Cayley space decomposition |
