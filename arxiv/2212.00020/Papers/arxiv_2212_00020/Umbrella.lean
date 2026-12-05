module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Wang, "Abstract Model of Continuous-Time
   Quantum Walk Based on Bernoulli Functionals and Perfect State Transfer", arXiv:2212.00020
   (v1), https://arxiv.org/abs/2212.00020. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2212_00020.BernoulliSpace
public import Papers.arxiv_2212_00020.UnitaryInvolutions
public import Papers.arxiv_2212_00020.LaplacianSpectrum
public import Papers.arxiv_2212_00020.QuantumWalk
public import Papers.arxiv_2212_00020.GraphAndTransfer
public import Papers.arxiv_2212_00020.HypercubeBridge

/-!
# Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals

Root umbrella module for the Lean 4 formalization (under standard Lean axioms) of Ce Wang,
*Abstract Model of Continuous-Time Quantum Walk Based on Bernoulli Functionals and Perfect State
Transfer* (`arXiv:2212.00020v1`).

## Submodules

- `Papers.arxiv_2212_00020.BernoulliSpace`: finite-subset index sets `\Gamma`, `\mathbb{N}_L`,
  `\Gamma_L`, the uncountable infinite-product Bernoulli probability space
  `(\Omega, \mathscr{F}, P)` with Kolmogorov uniqueness (including ordered `k`-tuple marginals
  and canonical bridges to `ProbabilityTheory.bernoulliMeasure` / `bernoulliProdMeasure`), the
  infinite-dimensional complex Hilbert space `\mathfrak{h} = L^2(\Omega, \mathscr{F}, P)`, and
  the canonical Walsh orthonormal basis `\{Z_\sigma \mid \sigma \in \Gamma\}`.
- `Papers.arxiv_2212_00020.UnitaryInvolutions`: canonical unitary involutions `\Xi_k`, product
  involutions `\Xi_\sigma`, finite-dimensional Hilbert subspaces `\mathfrak{h}_L` of dimension
  `2^{L+1}`, invariance of `\mathfrak{h}_L`, and restricted unitary involutions.
- `Papers.arxiv_2212_00020.LaplacianSpectrum`: discrete Laplacian `\Delta_L` on `\mathfrak{h}_L`,
  Hadamard–Walsh operators `\widehat{\Xi}^{(L)}_\sigma`, dual Walsh orthonormal basis
  `\{\widehat{Z}^{(L)}_\sigma \mid \sigma \in \Gamma_L\}`, Dirac spectral decomposition, exact
  spectrum and eigenspaces, and compiling counterexamples to the printed index set `\mathbb{N}_L`
  in the Subsection 3.1 spectrum corollary.
- `Papers.arxiv_2212_00020.QuantumWalk`: continuous-time quantum walk propagator
  `U_L(t) = \mathrm{e}^{\mathrm{i} t \Delta_L}`, `\pi`-periodicity, vacuum-start node
  probabilities, concentration at `t = \pi / 2`, time-average probability distribution
  `\overline{P}`, complementarity symmetry, double-factorial boundary values, and infinite-time
  Cesàro convergence.
- `Papers.arxiv_2212_00020.GraphAndTransfer`: `(L + 1)`-regular hypercube graph
  `(\Gamma_L, \sim)`, unitary equivalence between `\Delta_L` on `\mathfrak{h}_L` and the
  combinatorial graph Laplacian `\widetilde{\Delta}_L` on `C(\Gamma_L)`, characterization of
  perfect state transfer at `t = \pi / 2`, and non-degenerate intended-domain witnesses.
- `Papers.arxiv_2212_00020.HypercubeBridge`: group laws on `(\Gamma_L, \triangle)` and
  canonical bridges identifying `cubeGraph L` with `SimpleGraph.hypercubeGraph (L + 1)`,
  `graphLaplacian L` with `SimpleGraph.lapMatrix`, and `ctqwUnitary` / `HasPerfectStateTransfer`
  with `SimpleGraph.quantumWalk`, `SimpleGraph.HasPerfectStateTransferAt`, and
  `SimpleGraph.IsPeriodicGraph`.

## Source correspondence

- `arXiv:2212.00020v1`, Sections 1–2: `BernoulliSpace`, `UnitaryInvolutions`.
- `arXiv:2212.00020v1`, Subsection 3.1: `LaplacianSpectrum`.
- `arXiv:2212.00020v1`, Subsection 3.2 & Section 4: `QuantumWalk`.
- `arXiv:2212.00020v1`, Subsections 3.3–3.4: `GraphAndTransfer`, `HypercubeBridge`.

## Formalization notes

In `arXiv:2212.00020v1`, Subsection 3.1 (unnumbered Corollary, Equation `(3.7)`), the spectrum of
`\Delta_L` is written as `\{2k \mid k \in \mathbb{N}_L\}` where `\mathbb{N}_L = \{0, \dots, L\}`,
omitting the eigenvalue `2(L + 1)` attained on `\widehat{Z}^{(L)}_\emptyset`. Both the
counterexample (`erratum_spectrum_laplacianL_ne`, `erratum_spectrum_laplacianL_zero`) and the
repaired statement over `\mathbb{N}_{L+1}` (`spectrum_laplacianL_eq`, `eigenspace_laplacianL_eq`)
are formalized in `Papers.arxiv_2212_00020.LaplacianSpectrum`. See
`Papers/arxiv_2212_00020/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2212_00020

end Papers.arxiv_2212_00020
