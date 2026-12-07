# Formalization of arXiv:2207.11563v2 — *On the Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph theory*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Soňa Pavlíková and Daniel Ševčovič, *On the Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph theory*, `arXiv:2207.11563v2` (published in *Linear Algebra and its Applications* 673 (2023), 280–303, https://doi.org/10.1016/j.laa.2023.05.016)
- **Source**: `paper-bw.tex`
- **Root module**: `Papers/arxiv-2207.11563.lean` (namespaces `Papers.arxiv_2207_11563` and `Papers.arxiv_2207_11563.Graph`)
- **Upstream `PaperLib` / `TauCeti` foundations reused**:
  - `PaperLib.LinearAlgebra.Matrix.{GeneralizedInverse,SchurComplement}`
  - `PaperLib.Analysis.Matrix.SpectralPseudoinverse`
  - `PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic`
  - `PaperLib.Combinatorics.Discrepancy.Basic`
  - `PaperLib.Combinatorics.SimpleGraph.{Spectrum,PendantPruning,OddGirth}`
  - `PaperLib.Combinatorics.SpectralGraph.{BridgeSpectrum,BipartiteSpectrum,OddCycleMoments,SpectralRadius}`
  - `TauCeti.Analysis.Matrix.Eigenvalues.Basic`

## Source & Attribution

- **Title**: *On the Moore-Penrose pseudo-inversion of block symmetric matrices and its application in the graph theory*
- **Author(s)**: Sona Pavlikova, Daniel Sevcovic
- **Copyright**: Copyright © 2022 Sona Pavlikova, Daniel Sevcovic (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2207.11563 (`arXiv:2207.11563v2`); DOI: https://doi.org/10.1016/j.laa.2023.05.016; arXiv math.SP (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- Every compiled mathematical definition, proposition, theorem, corollary, remark, and concrete graph example in `paper-bw.tex` (`arXiv:2207.11563v2`) is formalized with zero `sorry`s strictly inside `namespace Papers.arxiv_2207_11563` (matrix results) and `namespace Papers.arxiv_2207_11563.Graph` (graph results).
- Throughout `paper-bw.tex`, $\mathbb{N}$ denotes the positive integers $\{1, 2, \dots\}$ (as reflected in the $1/k^2$ factor of Eq. (20) and the pendant-attachment parameters $k, l \in \mathbb{N}$); in Lean, where `ℕ` includes `0`, this convention is stated explicitly as `1 ≤ k` where required.
- Table 1 (`paper-bw.tex`, lines 727–766) reports external computational counts over McKay's database of connected graphs on $m \le 10$ vertices and is not re-enumerated in Lean.

## Mathematical Overview

1. **Real Moore–Penrose Calculus, Signature Matrices & Monotone / Spectral Properties (`SignatureMatrix.lean`)**:
   - Bridges `Matrix.pinv` (`PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`) with `Matrix.hermitianPseudoInverse` (`PaperLib.Analysis.Matrix.SpectralPseudoinverse`) on real symmetric matrices, establishing commutation, Kronecker and all-ones pseudoinverses, block-diagonal and bipartite off-diagonal pseudoinverses, signature conjugation, and nonzero eigenvalue inversion (`mem_spectrum_real_pinv_iff_of_isSymm`).
   - Formalizes positive and negative pseudo-invertibility (`IsPosPseudoInvertible`, `IsNegPseudoInvertible`) via `±1` diagonal signature matrices (`Discrepancy.IsSignVector`), proving the Collatz-type `ℓ∞` estimate `‖A.pinv *ᵥ (A *ᵥ x)‖ ≤ entrywiseL1Norm A.pinv * ‖b‖` (`norm_pinv_mulVec_mulVec_le`), cancellation `D₊ A^\dagger D₊ = - D_- A^\dagger D_-`, spectral symmetry of simultaneously positively and negatively pseudo-invertible matrices (`mem_spectrum_neg_iff_of_pos_neg`), matrix-level involutions, and a non-degenerate `Fin 2` joint witness.
2. **Banachiewicz–Schur Block Pseudoinverses & Block Signability (`BlockMoorePenrose.lean`)**:
   - Formalizes `(A, B)`-compatibility (`IsBlockCompatible`) on generalized Schur complements (`Matrix.genSchurComplement₂₂`), proving the Banachiewicz–Schur formula (`pinv_fromBlocks_of_isBlockCompatible`), its dual (`_swap`), uniqueness identities (`schur_identities_of_isBlockCompatible`), independence of the two compatibility equations (`exists_fin_two_blockCompatibility_independence`), and generalized Schur invertibility (`isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks`, `isUnit_fromBlocks_iff_isUnit_schur_of_isUnit`).
   - Proves the equivalence between simultaneous positive/negative pseudo-invertibility and permutational similarity to off-diagonal block form (`IsPermOffDiagBlock`, Theorem 1), together with sufficient block signability criteria (Theorem 2) and non-degenerate singular and invertible `Fin 2 ⊕ Fin 2` witnesses.
3. **Spectral Extremal Formulas, HOMO–LUMO Gap/Index & Block LMIs (`SpectralLMI.lean`)**:
   - Defines the least positive eigenvalue `leastPosEigenvalue`, largest negative eigenvalue `largestNegEigenvalue`, `homoLumoGap`, and `homoLumoIndex`, proving `λ₊(M) = λ_max(M^\dagger)⁻¹` and `λ₋(M) = λ_min(M^\dagger)⁻¹` (Eq. (4)), Loewner-order variational characterizations (Eq. (14)), nonlinear semidefinite programming formulations (Eqs. (15)–(16)), and Banachiewicz–Schur block LMI equivalences (Eqs. (17), (18)), paired with a joint `Fin 2 ⊕ Fin 2` witness and a compatibility-sharpness counterexample.
4. **Graph Integral & Pseudo-Invertibility, Involution, Connectedness & Bipartite Characterization (`GraphPseudoInverse.lean`)**:
   - Formalizes `Graph.IsIntegrallyInvertible`, `Graph.IsPosIntegrallyInvertible`, `Graph.IsNegIntegrallyInvertible`, `Graph.IsPosPseudoInvertible`, `Graph.IsNegPseudoInvertible`, signed inverse/pseudoinverse matrices, involution `(G^\dagger)^\dagger = G`, connectedness preservation (`Graph.connected_pseudoInverseSupport_iff`), and the bipartite characterization (Theorem 3, generalized to arbitrary finite simple graphs).
5. **Counterexample `pathGraph 5`, Star Graphs & Godsil–Royle (`GraphExamples.lean`)**:
   - Refutes the converse of Theorem 3 on `pathGraph 5` (Remarks 3 and 4), computes the pseudoinverse and spectrum multiset of star graphs `starGraph (0 : Fin (n + 1))` (Example 1), proves the full Godsil–Royle multiset spectral symmetry theorem (`Graph.isBipartite_iff_spectrumMultiset_map_neg_eq`) with a disconnected non-bipartite witness whose underlying eigenvalue *set* is symmetric, and establishes non-signability of `completeGraph (Fin 3)`.
6. **Bordered Block Matrices & Pendant Vertices (`BorderedMatrices.lean`)**:
   - Formalizes Proposition 5 (repaired for the exact zero-eigenvalue condition `2 ≤ k ∧ Nonempty m` and signability of `B`, with compiling `Fin 1` and `Fin 2` Lean counterexamples for both errata), the bipartite signature remark (`Graph.isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos`), and pendant-vertex graphs `G_B^{k,1}` (Proposition 6).
7. **Corona Self-Invertibility & Pendant Paths (`PendantPaths.lean`)**:
   - Formalizes corona self-invertibility `G_B^{1,1}` with explicit graph self-isomorphisms (`Graph.toGraphNegInverseMatrixAttachPendantsOneIso`, `Graph.toGraphPosInverseMatrixAttachPendantsOneIsoOfSign`) and pendant-path graphs `G_B^{1,l}` for odd and even `l` (Proposition 7).
8. **Concrete Graph & Molecule Witnesses (`MoleculeWitnesses.lean`)**:
   - Formalizes the concrete benchmarks `P_2^{2,1}`, fulvene `F_0` (`Graph.fulveneGraph`) with exact eigenvalues and `F_0^{2,1}`, and `C_{3+1}` (`Graph.triangleWithPendant`) with `C_{3+1}^{1,2}`.

## Source-to-Lean Correspondence

All declarations below reside in `Papers.arxiv_2207_11563` (prefix omitted for brevity; graph declarations reside in `Papers.arxiv_2207_11563.Graph`).

| Paper Item (`paper-bw.tex`) | Lean Module(s) | Key Declarations |
| :--- | :--- | :--- |
| Sec. 2, Moore–Penrose axioms Eqs. (2), (3), (10) (ll. 113–129, 393–408) | `SignatureMatrix.lean` | `isSymm_pinv`, `commute_pinv_of_isSymm`, `pinv_eq_hermitianPseudoInverse`, `pinv_fromBlocks_offDiag`, `mem_spectrum_real_pinv_iff_of_isSymm` |
| Sec. 2, Eq. (4), Loewner Eq. (14), HOMO–LUMO Eqs. (15)–(16), Block LMIs Eqs. (17), (18) (ll. 131–136, 621–681) | `SpectralLMI.lean` | `leastPosEigenvalue`, `largestNegEigenvalue`, `leastPosEigenvalue_and_largestNegEigenvalue_eq_inv_pinv`, `isGreatest_smul_pinv_le_one_leastPosEigenvalue`, `isGreatest_neg_smul_pinv_le_one_largestNegEigenvalue`, `homoLumoGap`, `homoLumoIndex`, `isGreatest_homoLumoGap`, `isGreatest_homoLumoIndex`, `smul_pinv_fromBlocks_le_one_iff_posSemidef`, `neg_smul_pinv_fromBlocks_le_one_iff_posSemidef` |
| Sec. 2, Def. 1, Eqs. (7), (8), Prop. 1 & Remark 1 (ll. 161–260) | `BlockMoorePenrose.lean` | `IsBlockCompatible`, `blockUpperShear_mul_fromBlocks_mul_transpose`, `pinv_fromBlocks_of_isBlockCompatible`, `pinv_fromBlocks_of_isBlockCompatible_swap`, `schur_identities_of_isBlockCompatible`, `exists_fin_two_blockCompatibility_independence` |
| Sec. 2, Prop. 2 & Remark 2 (ll. 263–275) | `BlockMoorePenrose.lean` | `isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks`, `isUnit_fromBlocks_iff_isUnit_schur_of_isUnit`, `exists_fin_one_isUnit_schur_not_isUnit_fromBlocks` |
| Sec. 2, Def. 2, Prop. 3, Prop. 4 (ll. 280–340) | `SignatureMatrix.lean` | `IsPosPseudoInvertible`, `IsNegPseudoInvertible`, `norm_pinv_mulVec_mulVec_le`, `norm_le_entrywiseL1Norm_inv_mul`, `diagonal_conj_pinv_eq_neg`, `mem_spectrum_neg_iff_of_pos_neg` |
| Sec. 2, Eq. (9), Thm. 1, Thm. 2 (ll. 362–618) | `BlockMoorePenrose.lean` | `IsPermOffDiagBlock`, `submatrix_eq_transpose_mul_pequiv`, `isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isPermOffDiagBlock`, `isPermOffDiagBlock_of_pos_of_neg`, `isPos_and_isNeg_pseudoInvertible_fromBlocks_offDiag_iff`, `IsPosPseudoInvertible.fromBlocks_of_isBlockCompatible`, `IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible` |
| Sec. 3, Defs. 3, 4, 5, Involution, Connectedness & Thm. 3 (ll. 692–787) | `GraphPseudoInverse.lean` | `Graph.IsIntegrallyInvertible`, `Graph.IsPosIntegrallyInvertible`, `Graph.IsNegIntegrallyInvertible`, `Graph.IsPosPseudoInvertible`, `Graph.IsNegPseudoInvertible`, `Graph.posPseudoInverseMatrix_involution`, `Graph.negPseudoInverseMatrix_involution`, `Graph.connected_pseudoInverseSupport_iff`, `Graph.isPosPseudoInvertible_iff_isNegPseudoInvertible_of_isBipartite`, `Graph.isBipartite_of_isPosPseudoInvertible_of_isNegPseudoInvertible` |
| Sec. 2–3, Remarks 3, 4, Ex. 1, Remark 5 (ll. 342–359, 791–821) | `GraphExamples.lean` | `Graph.not_isPosPseudoInvertible_pathGraph_five`, `Graph.not_isNegPseudoInvertible_pathGraph_five`, `Graph.pinv_adjMatrix_starGraph`, `Graph.spectrumMultiset_starGraph`, `Graph.isBipartite_iff_spectrumMultiset_map_neg_eq` |
| Sec. 3, Prop. 5, Remark 6 & Prop. 6 (ll. 828–906) | `BorderedMatrices.lean` | `borderedBlockMatrix`, `pinv_borderedBlockMatrix`, `zero_mem_spectrum_borderedBlockMatrix_iff`, `mem_spectrum_borderedBlockMatrix_iff`, `isNegPseudoInvertible_borderedBlockMatrix_of_exists_sign`, `isPosPseudoInvertible_borderedBlockMatrix_of_exists_sign`, `Graph.isBipartite_iff_exists_diagonal_conj_adjMatrix_nonpos`, `Graph.isNegPseudoInvertible_attachPendants_const`, `Graph.isPosPseudoInvertible_attachPendants_const_of_isBipartite` |
| Sec. 3, Corollary 1 & Prop. 7 (ll. 915–919, 955–1066) | `PendantPaths.lean` | `Graph.isNegIntegrallyInvertible_attachPendants_one`, `Graph.toGraphNegInverseMatrixAttachPendantsOneIso`, `Graph.attachPendantPaths`, `Graph.graphpendantpathes` |
| Sec. 3, Concrete Witnesses `P_2^{2,1}`, `F_0`, `C_{3+1}` (ll. 922–977, 1127) | `MoleculeWitnesses.lean` | `Graph.isPos_and_isNeg_pseudoInvertible_pathGraph_two_attachPendants_two`, `Graph.fulveneGraph`, `Graph.fulveneGraph_mem_spectrum`, `Graph.triangleWithPendant`, `Graph.triangleWithPendant_attachPendantPaths_two_pos_and_not_neg` |

## Formalization Notes

Genuine mathematical errors in Proposition 5 (spurious `0 ∈ σ(M)` at `k = 1`, and missing signability/nonnegativity on `B` for negative pseudo-invertibility) are documented below with compiling `Fin 1` and `Fin 2` Lean 4 counterexamples and sharp repaired theorems in `namespace Papers.arxiv_2207_11563` (verified under standard Lean axioms only).

*(Note on convention: throughout `paper-bw.tex`, $\mathbb{N}$ denotes the positive integers
$\{1, 2, \dots\}$, as reflected in the factor $1/k^2$ in Eq. (20) and the
pendant constructions $G_B^{k,1}$, $G_B^{1,l}$. In Lean, where `ℕ` includes `0`, this convention is
stated explicitly as `1 ≤ k` and is not counted as an erratum.)*

---

### 1. Spurious unconditional inclusion $0 \in \sigma(\mathscr{M})$ at $k = 1$ in Proposition 5

- **Source location**: `paper-bw.tex`, lines 840–842 (`arXiv:2207.11563v2`):
  $$\sigma(\mathscr{M}) = \{ \lambda \in \mathbb{R}, \ \lambda = 0, \ \text{or} \ \lambda = (\mu \pm \sqrt{\mu^2 + 4k}) / 2, \ \text{for some} \ \mu \in \sigma(B) \}.$$
- **Mathematical explanation**: For $k = 1$, the bordered matrix is
  $\mathscr{M} = \begin{pmatrix} 0 & I_m \\ I_m & B \end{pmatrix}$, which is invertible for every
  $B \in \mathbb{R}^{m \times m}$ with explicit inverse
  $\mathscr{M}^{-1} = \begin{pmatrix} -B & I_m \\ I_m & 0 \end{pmatrix}$ and
  $\det \mathscr{M} = (-1)^m \ne 0$. Hence $0 \notin \sigma(\mathscr{M})$ at $k = 1$ (even when $B$
  is the adjacency matrix of a connected simple graph such as $\mathbb{P}_2$ on $m = 2$ vertices).
  For $k \ge 1$, zero belongs to $\sigma(\mathscr{M})$ if and only if $k \ge 2$ and $m \ge 1$.
- **Compiling Lean 4 counterexamples** (`Papers/arxiv-2207.11563/BorderedMatrices.lean`, standard Lean axioms):
  - `Papers.arxiv_2207_11563.erratum_borderedmatrix_one_k_zero_notMem_spectrum` ($m = 1$, $k = 1$, $B = (1)$)
  - `Papers.arxiv_2207_11563.erratum_borderedmatrix_one_k_zero_notMem_spectrum_fin_two` ($m = 2$, $k = 1$, $B = A(\mathbb{P}_2)$)
- **Sharp repaired theorems** (`Papers/arxiv-2207.11563/BorderedMatrices.lean`):
  - `Papers.arxiv_2207_11563.zero_mem_spectrum_borderedBlockMatrix_iff`
    (`0 ∈ spectrum ℝ (borderedBlockMatrix B k) ↔ 2 ≤ k ∧ Nonempty m` for `1 ≤ k`)
  - `Papers.arxiv_2207_11563.mem_spectrum_borderedBlockMatrix_iff`

---

### 2. Missing signability / nonnegativity hypothesis on $B$ for negative pseudo-invertibility in Proposition 5

- **Source location**: `paper-bw.tex`, line 854
  (*"The matrix $\mathscr{M}$ is negatively pseudo-invertible"*) and proof line 888
  (*"Hence $\mathscr{M}^\dagger$ is signable to nonpositive matrix by the signature matrix
  $D = \mathrm{diag}(I, \ldots, I, -I)$"*), `arXiv:2207.11563v2`.
- **Mathematical explanation**: Line 888 tacitly assumes $B \ge 0$ (which holds when $B$ is a graph
  adjacency matrix, as in Proposition 6, but fails for general
  symmetric nonsingular real matrices $B \in \mathbb{R}^{m \times m}$). By Eq. (20),
  the $(1, 1)$ block of $\mathscr{M}^\dagger$ is $-\frac{1}{k^2} (\mathbf{1} \otimes B)$. When
  $B = -I_m$ ($m \ge 1$, symmetric and nonsingular), every diagonal entry of the $(1, 1)$ block of
  $\mathscr{M}^\dagger$ equals $+1/k^2 > 0$. Since diagonal entries are invariant under conjugation
  by any $\pm 1$ diagonal signature matrix ($s_i \cdot (1/k^2) \cdot s_i = 1/k^2 > 0$), $\mathscr{M}$
  is **not** negatively pseudo-invertible (for every $k \ge 1$, including singular cases $k \ge 2$).
  Negative pseudo-invertibility holds whenever $B$ is signable to a nonnegative matrix
  ($D_+ B D_+ \ge 0$, in particular whenever $B \ge 0$).
- **Compiling Lean 4 counterexamples** (`Papers/arxiv-2207.11563/BorderedMatrices.lean`, standard Lean axioms):
  - `Papers.arxiv_2207_11563.erratum_borderedmatrix_neg_pseudoInvertible_fails` ($m = 1$, $k = 1$, $B = (-1)$)
  - `Papers.arxiv_2207_11563.erratum_borderedmatrix_neg_pseudoInvertible_fails_fin_two` ($m = 2$, $k = 2$, $B = -I_2$)
- **Sharp repaired theorems** (`Papers/arxiv-2207.11563/BorderedMatrices.lean`):
  - `Papers.arxiv_2207_11563.isNegPseudoInvertible_borderedBlockMatrix_of_exists_sign`
  - `Papers.arxiv_2207_11563.isNegPseudoInvertible_borderedBlockMatrix_of_nonneg`

---

### Non-Theorem Proof and Expository Notes (Statement Faithfulness Unaffected)

- **Section 2, Proposition 2 & Remark 2 (lines 263–275)**: Proposition 2 states that $A$ is symmetric, which is unused (`isUnit_genSchurComplement₂₂_of_isUnit_fromBlocks` omits `A.IsSymm`); similarly, Remark 2 assumes both $A$ and $B$ are invertible for $\mathrm{IsUnit}(\mathscr{M}) \iff \mathrm{IsUnit}(A - K B^{-1} K^T)$, whereas `IsUnit A` is redundant (`isUnit_fromBlocks_iff_isUnit_schur_of_isUnit` assumes only `IsUnit B`).
- **Section 2, Proposition 3 (lines 290–302)**: `norm_pinv_mulVec_mulVec_le` omits the redundant assumption `0 ≤ b`, as `∀ i, -b i ≤ (A *ᵥ x) i ∧ (A *ᵥ x) i ≤ b i` already implies `∀ i, 0 ≤ b i`.
- **Section 2, Remark 3 (line 358)**: describes $\mathbb{P}_5$ as the
  smallest simple connected graph whose adjacency matrix is neither positively nor negatively
  pseudo-invertible, omitting the qualifier "bipartite" (or "with symmetric spectrum") stated in
  Remark 4 (line 795). Among all connected simple graphs, $K_3$ on $3$ vertices is
  already neither positively nor negatively pseudo-invertible (consistent with Table 1
  at $m = 3$; proved in `Papers.arxiv_2207_11563.Graph.not_isPosPseudoInvertible_completeGraph_fin_three`
  and `Papers.arxiv_2207_11563.Graph.not_isNegPseudoInvertible_completeGraph_fin_three`).
- **Section 2, proof of Theorem 1 iii) (line 580)**: writes
  $D = \mathrm{diag}(D_B, D_A)$ where $\mathrm{diag}(D_A, D_B)$ matches the $n \times n$ and
  $m \times m$ block dimensions.
- **Section 2, proof of Theorem 2 (lines 600–617)**: for the negative counterpart,
  the opposite sign pairing ($\mathrm{diag}(D_A, D_B)$ when $D_A K D_B \ge 0$ and
  $\mathrm{diag}(D_A, -D_B)$ when $D_A K D_B \le 0$) is needed
  (`Papers.arxiv_2207_11563.IsNegPseudoInvertible.fromBlocks_of_isBlockCompatible`).
- **Section 2, block LMIs Eqs. (17) and (18) (lines 645–678)**: the prose
  derivation relies tacitly on `(A, B)`-compatibility from Eq. (7); our equivalence theorems
  state `IsBlockCompatible A B K` explicitly, and
  `Papers.arxiv_2207_11563.exists_fin_two_not_isBlockCompatible_ineqmu_fails` confirms sharpness. Moreover, Eqs. (17) and (18) hold for all real scalars $\mu, \eta \in \mathbb{R}$, not only $\mu, \eta \ge 0$, so `smul_pinv_fromBlocks_le_one_iff_posSemidef` and `neg_smul_pinv_fromBlocks_le_one_iff_posSemidef` omit those unused sign assumptions.
- **Section 3, Theorem 3 (lines 770–778)**: assumes the graph is connected; connectedness is unused in both parts i) and ii), so our theorems hold for arbitrary finite simple graphs.
- **Section 3, proof of Proposition 7 (lines 1023, 1025–1030)**: line
  1023 writes $B^{-1} K^T S_A^{-1} K B^{-1} = -B^{-1}$ for even $l$ (in fact the product is $0$,
  giving $+B^{-1}$ in the $(2,2)$ block as shown in lines 1029 and 1047), and lines 1027–1030
  display $+B^{-1}$ instead of $-B^{-1}$ in the $(2,3)$ and $(3,2)$ blocks of $\mathscr{M}^{-1}$
  for $l = 2$. Proposition 7 itself holds as stated for all $l \ge 1$
  (and $l = 0$ as well, proved in `Papers.arxiv_2207_11563.Graph.graphpendantpathes`).
- **Section 3, fulvene signature typo (line 1127)**: prints `diag(-1,-1,1,1,1-1)` with a missing
  comma for `diag(-1,-1,1,1,1,-1)` (`Papers.arxiv_2207_11563.Graph.isNegIntegrallyInvertible_fulveneGraph`).

## Module Breakdown

| Module | Lines |
| :--- | ---: |
| `Papers/arxiv-2207.11563/SignatureMatrix.lean` | 857 |
| `Papers/arxiv-2207.11563/BlockMoorePenrose.lean` | 1,271 |
| `Papers/arxiv-2207.11563/SpectralLMI.lean` | 1,207 |
| `Papers/arxiv-2207.11563/GraphPseudoInverse.lean` | 876 |
| `Papers/arxiv-2207.11563/GraphExamples.lean` | 757 |
| `Papers/arxiv-2207.11563/BorderedMatrices.lean` | 742 |
| `Papers/arxiv-2207.11563/PendantPaths.lean` | 1,086 |
| `Papers/arxiv-2207.11563/MoleculeWitnesses.lean` | 306 |
| `Papers/arxiv-2207.11563.lean` | 141 |
| **Total (`Papers/arxiv-2207.11563*`)** | **7,243** |
