# Formalization of `arXiv:2211.02544v2`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

*Kronecker coefficients from algebras of bi-partite ribbon graphs* by Joseph Ben Geloun and Sanjaye Ramgoolam (`arXiv:2211.02544v2`, DOI: `10.1140/epjs/s11734-023-00850-4`, Eur. Phys. J. Spec. Top., 2023).

## Scope

All mathematical definitions, constructions, propositions, theorems, corollaries, and proofs in `PCA-Kronecker-Review_Submitted_arXiv.tex` (`arXiv:2211.02544v2`) are formalized in Lean 4 inside `namespace Papers.arxiv_2211_02544` and exported via [Papers/arxiv_2211_02544.lean](Papers/arxiv_2211_02544/). All results are proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Two mathematical errata in `arXiv:2211.02544v2` are documented with verified counterexamples and sharp repairs in [Formalization Notes](#formalization-notes):
1. The Gaussian weight normalization factor $\frac{1}{2}$ in Section 2 (`e^{-(1/2) tr(Z Z^\dagger)}` yields `2 \delta^i_l \delta^k_j` rather than `\delta^i_l \delta^k_j`; repaired with `e^{-tr(Z Z^\dagger)}`).
2. The per-block dimension-additivity equation `(dim+sing)` in Section 4 (fails at $n = 5$ for the trivial triple `((5), (5), (5))` because `P^{R_1,R_2,R_3}(V_{\mathrm{pairs}^+}) \cap P^{R_1,R_2,R_3}(V_{\mathrm{singlets}}) \neq \{0\}`; repaired via Grassmann's formula, while the global singlet sum identity `(sumsinglets)` holds unconditionally).

## Module Map

| Module | Paper Section | Key Formalized Results |
| --- | --- | --- |
| [`MatrixModel.lean`](Papers/arxiv_2211_02544/MatrixModel.lean) | Section 2 | Complex Gaussian matrix model (`complexMatrixGaussianMeasure`), $U(N)$-invariance, permutation observables $\mathcal{O}_\sigma(Z)$, correlators $\langle \mathcal{O}_{\sigma_1}(Z)\mathcal{O}_{\sigma_2}(Z^\dagger)\rangle$, worldsheet normalization Eq. `(corrWS)`, Euler characteristic $2 - 2h = C(\mathcal{C}_1) + C(\mathcal{C}_2) + C(\mathcal{C}_3) - n$, and Erratum 1 counterexample (`integral_mul_conjTranspose_halfActionComplexGaussianMeasure_ne_one`). |
| [`RibbonCounting.lean`](Papers/arxiv_2211_02544/RibbonCounting.lean) | Section 3.1 | Bijections among rank-3 tensor contractions (Figure 1), gauge-fixed diagonal conjugation orbits Eq. `(orbitad)`, `PermutationTriple.IsoClass`, and `BipartiteRibbonGraph`; Burnside formula Eq. `(blem)` (`ribCount_eq_sum_symFactor`); Kronecker sum-of-squares identity (`ribCount_eq_sum_spechtKroneckerCoeff_sq`). |
| [`RibbonAlgebra.lean`](Papers/arxiv_2211_02544/RibbonAlgebra.lean) | Section 3.2–3.3 | Permutation centralizer algebra $\mathcal{K}(n) \subset \mathbb{C}[S_n]^{\otimes 2}$ (`KAlgebra`), orbit basis $\{E_r\}$ (`orbitBasis`, `finrank_KAlgebra`), sesquilinear inner product $g$ (`gInner`), inversion involution $S$ (`SInv`, `orbitConj`), non-degenerate symmetric pairing $\boldsymbol{\delta}_2$ (`bdel2`), and semisimplicity (`isSemisimpleRing_KAlgebra`). |
| [`CenterOperators.lean`](Papers/arxiv_2211_02544/CenterOperators.lean) | Section 3.3 | Single-cycle class sums $T_k$ (`singleCycleSum`), central Hermitian reconnection operators $T_k^{(i)}$ Eq. `(tki)` (`tOp`, `tOp_mem_center_KAlgebra`, `isSelfAdjoint_tOpCLM`), and unitary time evolution $E_r(t) = e^{-it T_k^{(i)}} E_r$ (`evolveRibbonState`, `gInner_evolveRibbonState`). |
| [`CenterGeneration.lean`](Papers/arxiv_2211_02544/CenterGeneration.lean) | Section 3.3 | Integrality of normalized central characters $\chi_R(T_p)/d(R) \in \mathbb{Z}$ Eq. `(chiint)` (`normCentralChar`, `normSingleCycleChar`), generation of $\mathcal{Z}(\mathbb{Q}[S_n])$ up to $k_*(n)$ (`kStar`, `singleCycleGenSubalgebra_eq_top_of_kStar_le`), and Proposition 2 (`PropTkFS`: `partitionTriple_eq_of_normSingleCycleChar_eq`). |
| [`RealSpecht.lean`](Papers/arxiv_2211_02544/RealSpecht.lean) | Section 3.2 | Real orthogonal Specht representations (`realSpechtRep`), orthogonal matrix entries $D^R_{ij}(\sigma)$ (`spechtMat`), and Schur orthogonality (`sum_spechtMat_mul_spechtMat`). |
| [`ClebschGordan.lean`](Papers/arxiv_2211_02544/ClebschGordan.lean) | Section 3.2 | Real orthonormal Clebsch–Gordan intertwiners $C^{R_1,R_2;R_3,\tau}_{i_1,i_2;i_3}$ (`cgCoeff`, `cgCoeff_intertwines`, `cgCoeff_orthog`, `cgCoeff_complete`). |
| [`ReconnectionMatrices.lean`](Papers/arxiv_2211_02544/ReconnectionMatrices.lean) | Section 3.3 | Non-negative integer matrix elements $(\mathcal{M}_k^{(i)})_r^s$ of $T_k^{(i)}$ in the geometric basis $\{E_r\}$ Eq. `(Ter)` (`tOpMatrixNat`, `tOpMatrixInt`, `tOp_mul_orbitElem`, `toMatrix_orbitBasis_lmul_tOp`). |
| [`FourierBasis.lean`](Papers/arxiv_2211_02544/FourierBasis.lean) | Section 3.2–3.3 | Fourier basis $Q^{R_1,R_2,R_3}_{\tau_1,\tau_2}$ Eq. `(qbasis)` (`fourierElem`, `fourierBasis`), matrix-unit multiplication, $S$-transposition (`SInv_fourierElem`), Wedderburn–Artin isomorphism (`wedderburnArtinEquiv`), Proposition 1 (`propTaQo`: `tOp_mul_fourierElem`), central block idempotents (`centralBlockIdem`), and multiplicative generation of $\mathcal{Z}(\mathcal{K}(n))$ (`center_KAlgebra_eq_adjoin_tOp`). |
| [`SpectralProjection.lean`](Papers/arxiv_2211_02544/SpectralProjection.lean) | Section 3.4 & 4 | Block subspaces $V^{\mathrm{Rib}(n):R_1,R_2,R_3}$ Eq. `(VR1R2R3)` (`fourierBlock`), projectors $P^{R_1,R_2,R_3}$ (`blockProj`), stacked integer matrix $\mathcal{L}_{R_1,R_2,R_3}$ Eqs. `(stack)`/`(Xv)` (`stackedMatrixInt`, `fourierBlockEquivKerStacked`), $S$-eigenspaces, Eq. `(dim-)` (`finrank_map_blockProj_pairsMinusSubspace`), Grassmann repair of Eq. `(dim+sing)` (`finrank_fourierBlockPlus_add_inf`), and global singlet identity Eq. `(sumsinglets)` (`card_singletRibbonGraphs_eq_sum_kronecker`). |
| [`HermiteLattices.lean`](Papers/arxiv_2211_02544/HermiteLattices.lean) | Section 4 | Integer/rational/complex kernel rank invariance, HNF unimodular decomposition of $\mathcal{L}_{R_1,R_2,R_3}^T$ (`exists_hnf_decomposition_stackedMatrixTranspose`), Theorem 1 (`theo:C2`: `theorem_C2_hnf_sublattice`, rank $C^2$ sublattice with canonical HNF basis and `IsZLattice ℝ` realization), and Theorem 2 (`addLatt`: `theorem_addLatt_three_sublattices`, three constructible HNF sublattices of dimensions $C(C+1)/2$, $C(C-1)/2$, and $C$). |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2211_02544/ErrataCounterexamples.lean) | Section 4 | Counterexample to Eq. `(dim+sing)` at $n = 5$ for the trivial triple `((5),(5),(5))` (`erratum_dimPlusSing_counterexample`) and concrete non-vacuity witnesses (`witness_trivTriple_five`, `witness_nonSinglet_five`). |

## Source & Attribution

- **Title**: *Kronecker coefficients from algebras of bi-partite ribbon graphs*
- **Author(s)**: Joseph Ben Geloun, Sanjaye Ramgoolam
- **Copyright**: Copyright © 2022 Joseph Ben Geloun, Sanjaye Ramgoolam (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.02544 (`arXiv:2211.02544v2`); DOI: https://doi.org/10.1140/epjs/s11734-023-00850-4; Eur. Phys. J. Spec. Top. (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

This file records mathematical statements in `PCA-Kronecker-Review_Submitted_arXiv.tex` (`arXiv:2211.02544v2`) that are mathematically false as written under the paper's standing assumptions, together with verified counterexamples and sharp repairs.

### 1. Gaussian Weight Normalization Factor in Section 2

- **Location**: `PCA-Kronecker-Review_Submitted_arXiv.tex`, Section 2, lines 228–238 and 246–249 (the complex Gaussian matrix model partition function $\mathcal{Z} = \int [dZ]\, e^{-\frac{1}{2}\mathrm{tr}(Z Z^\dagger)}$ and quadratic expectation $\langle Z^i_j (Z^\dagger)^k_l \rangle = \delta^i_l \delta^k_j$).
- **Issue**: For a standard complex variable $z = x + iy$ with $[dz] = dx\,dy$, the weight $e^{-\frac{1}{2}|z|^2} = e^{-\frac{1}{2}(x^2 + y^2)}$ gives variance $\mathbb{E}[|z|^2] = \mathbb{E}[x^2] + \mathbb{E}[y^2] = 1 + 1 = 2$, not $1$. Consequently, under the written action $-\frac{1}{2}\mathrm{tr}(Z Z^\dagger)$ on $N \times N$ complex matrices, the quadratic propagator is $\langle Z^i_j (Z^\dagger)^k_l \rangle = 2\,\delta^i_l \delta^k_j$ rather than $\delta^i_l \delta^k_j$, and degree-$n$ correlators pick up an extra factor of $2^n$.
- **Verified counterexamples**: In [`MatrixModel.lean`](Papers/arxiv_2211_02544/MatrixModel.lean):
  - `Papers.arxiv_2211_02544.integral_mul_conjTranspose_halfActionComplexGaussianMeasure`: proves $\langle Z^i_j (Z^\dagger)^k_l \rangle = 2\,\delta^i_l \delta^k_j$ under `halfActionComplexGaussianMeasure N` (density proportional to $e^{-\frac{1}{2}\mathrm{tr}(Z Z^\dagger)}$).
  - `Papers.arxiv_2211_02544.integral_mul_conjTranspose_halfActionComplexGaussianMeasure_ne_one`: shows for every $N \ge 1$ that the $(0,0)$ diagonal expectation equals $2 \ne 1$.
  - `Papers.arxiv_2211_02544.integral_exp_neg_half_norm_sq_ratio`: proves directly for Lebesgue measure on $\mathbb{C}$ that $\bigl(\int_{\mathbb{C}} e^{-\frac{1}{2}\|z\|^2} \|z\|^2\,dz\bigr) / \bigl(\int_{\mathbb{C}} e^{-\frac{1}{2}\|z\|^2}\,dz\bigr) = 2 \ne 1$.
- **Sharp repair**: Using the standard complex Gaussian weight $e^{-\mathrm{tr}(Z Z^\dagger)}$ (`complexMatrixGaussianMeasure N` in [`MatrixModel.lean`](Papers/arxiv_2211_02544/MatrixModel.lean)), `integral_mul_conjTranspose_complexMatrixGaussianMeasure` yields $\langle Z^i_j (Z^\dagger)^k_l \rangle = \delta^i_l \delta^k_j$, and all subsequent Section 2 correlator and worldsheet identities hold verbatim.

### 2. Per-Block Dimension Additivity in Eq. `(dim+sing)` (Section 4)

- **Location**: `PCA-Kronecker-Review_Submitted_arXiv.tex`, Section 4, lines 578–584, Eq. `(dim+sing)`:
  $$\mathrm{Dim}\bigl(V^{\mathrm{Rib}(n) : R_1, R_2, R_3}_{S=+1}\bigr) = \mathrm{Dim}\bigl(P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+}\bigr) + \mathrm{Dim}\bigl(P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}\bigr).$$
- **Issue**: Although $V^{\mathrm{Rib}(n)}_{S=+1} = V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+} \oplus V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}$ is a direct sum globally and $P^{R_1, R_2, R_3}$ maps $V^{\mathrm{Rib}(n)}_{S=+1}$ onto $V^{\mathrm{Rib}(n) : R_1, R_2, R_3}_{S=+1}$, the projected subspaces $P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+}$ and $P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}$ need not have trivial intersection. When their intersection is nonzero, the sum of their dimensions strictly exceeds $\mathrm{Dim}\bigl(V^{\mathrm{Rib}(n) : R_1, R_2, R_3}_{S=+1}\bigr)$.
- **Verified counterexample**: In [`ErrataCounterexamples.lean`](Papers/arxiv_2211_02544/ErrataCounterexamples.lean), `Papers.arxiv_2211_02544.erratum_dimPlusSing_counterexample` proves that at $n = 5$ for the trivial partition triple $R_1 = R_2 = R_3 = (5)$ (`trivTriple 5`), where $C((5),(5),(5)) = 1$:
  - $\mathrm{Dim}\bigl(V^{\mathrm{Rib}(5):(5),(5),(5)}_{S=+1}\bigr) = 1$,
  - $\mathrm{Dim}\bigl(P^{(5),(5),(5)} V^{\mathrm{Rib}(5)}_{\mathrm{pairs}^+}\bigr) = 1$ (witnessed by the non-singlet pair $((1\,2)(3\,4), (0\,1\,2\,3))$ in $S_5$),
  - $\mathrm{Dim}\bigl(P^{(5),(5),(5)} V^{\mathrm{Rib}(5)}_{\mathrm{singlets}}\bigr) = 1$ (witnessed by the identity singlet $(\mathrm{id}, \mathrm{id})$),
  - $\mathrm{Dim}\bigl(P^{(5),(5),(5)} V^{\mathrm{Rib}(5)}_{\mathrm{pairs}^+} \cap P^{(5),(5),(5)} V^{\mathrm{Rib}(5)}_{\mathrm{singlets}}\bigr) = 1$,
  - hence $1 \ne 1 + 1 = 2$.
- **Sharp repair**: In [`SpectralProjection.lean`](Papers/arxiv_2211_02544/SpectralProjection.lean), `Papers.arxiv_2211_02544.finrank_fourierBlockPlus_add_inf` proves the exact Grassmann identity:
  $$\mathrm{Dim}\bigl(V^{\mathrm{Rib}(n) : R_1, R_2, R_3}_{S=+1}\bigr) + \mathrm{Dim}\bigl(P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+} \cap P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}\bigr) = \mathrm{Dim}\bigl(P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{pairs}^+}\bigr) + \mathrm{Dim}\bigl(P^{R_1, R_2, R_3} V^{\mathrm{Rib}(n)}_{\mathrm{singlets}}\bigr).$$
  The paper's downstream Theorem 2 (`addLatt`) and global singlet identity Eq. `(sumsinglets)` do not depend on per-block disjointness and hold unconditionally (`theorem_addLatt_three_sublattices` in [`HermiteLattices.lean`](Papers/arxiv_2211_02544/HermiteLattices.lean) and `card_singletRibbonGraphs_eq_sum_kronecker` in [`SpectralProjection.lean`](Papers/arxiv_2211_02544/SpectralProjection.lean)).
