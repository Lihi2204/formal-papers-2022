# `arxiv-2206.09324` — Choi Matrices Revisited

Lean 4 formalization (`sorry`-free, under standard Lean axioms) of:

> Seung-Hyeok Kye, *Choi matrices revisited*, `arXiv:2206.09324v1` (2022), J. Math. Phys. 63 (2022),
> 092202, staged at `main.tex`.

All sound definitions and results in `main.tex`—classical Choi–Jamiołkowski theory,
$\mathbb{CP}^\circ = \mathbb{CP}$, Theorem 1, vector-Choi nonsingularity, and generalized Choi
bijectivity—are formalized unconditionally in `namespace Papers.arxiv_2206_09324`. The unguarded
implication `(i) ⇒ (iv)` in Theorem 2 (`main.tex:329–342`) is false as stated and is refuted by
explicit Lean 4 counterexamples on $M_1(\mathbb{C})$ and $M_2(\mathbb{C})$
(`Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_ketBra_fin2`,
`Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_tfae_fin2`), alongside an unconditional
four-way characterization (`paulsenShultz_basis_tfae`) and a sharp repaired four-way equivalence
(`paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`). See `## Refuted Key Results` and
`## Formalization Notes` below.

---

## Source & Attribution

- **Title**: *Choi matrices revisited*
- **Author(s)**: Seung-Hyeok Kye
- **Copyright**: Copyright © 2022 Seung-Hyeok Kye (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.09324 (`arXiv:2206.09324v1`); DOI: https://doi.org/10.1063/5.0107646; J. Math. Phys. 63 (2022), 092202
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

- **Theorem 2 `(iv)`** (`main.tex:322–342`, `arXiv:2206.09324v1`): The claimed equivalence
  between the Paulsen–Shultz Choi correspondence `(i)` (or `(ii)`, `(iii)`) and the pointwise
  ket-bra basis condition `(iv)` ($b_{ij} = |\zeta_i\rangle\langle\zeta_j|$ for a basis
  $\{|\zeta_i\rangle\}$ of $\mathbb{C}^n$) is false as stated. Refuted under standard Lean axioms by
  `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_ketBra_fin2`,
  `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_tfae_fin2`,
  `Papers.arxiv_2206_09324.exists_basis_fin1_paulsenShultzM_eq_adMap_not_ketBra`,
  `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra`, and
  `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_isUnit_entry`.
**Downstream results not formalized (depend on refuted Theorem 2 `(iv)`)**: None (Theorem 2 is
the final theorem in `main.tex`; clauses `(i)`–`(iii)` and the bipartite tensor-sum condition at
`main.tex:323` are proved unconditionally in `Papers.arxiv_2206_09324.paulsenShultz_basis_tfae`,
and the full four-way equivalence including `(iv)` is proved under
`IsCompletelyPositive (paulsenShultzC B)` in
`Papers.arxiv_2206_09324.paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`).

## Mathematical Summary

For linear maps $\varphi : M_n(\mathbb{C}) \to M_m(\mathbb{C})$ between finite-dimensional complex
matrix $C^*$-algebras, all declarations live in `namespace Papers.arxiv_2206_09324` and cover:
1. **Classical Choi–Jamiołkowski theory**: de Pillis's Hermitianity correspondence
   (`forall_isSelfAdjoint_iff_isSelfAdjoint_choiMatrix`), Jamiołkowski's block-positivity
   characterization of positive maps (`forall_nonneg_iff_isBlockPositive_choiMatrix`), Choi's
   positivity characterization of completely positive maps, and bilinear cone self-duality
   $\mathbb{CP}^\circ = \mathbb{CP}$ (`dualCone_completelyPositive`).
2. **Generalized and vector-induced Choi correspondences (Theorem 1)**: for $S = C_\sigma \in
   M_n(M_n(\mathbb{C}))$ ($n \ge 1$, `[Nonempty n]`), the eight-way equivalence
   (`choi_correspondence_tfae`, `choiMatrix_correspondence_tfae`) between the Choi correspondence of
   $S$, complete-positivity preservation under precomposition with $\sigma$, cone-image preservation
   under postcomposition with $\sigma$, complete order isomorphism of $\sigma$, inner conjugation
   $\sigma = \mathrm{Ad}_s$ by a nonsingular matrix $s \in M_n(\mathbb{C})^\times$, rank-$1$
   positivity of $S$ with full Schmidt rank $|n|$ of its range vector, and universal / existential
   bipartite basis ket-bra decompositions, together with the unconditional seven-way equivalence
   (`choi_correspondence_unconditional_tfae`), unconditional $\mathrm{Ad}_s$ characterization
   (`satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap`), empty-index boundary
   sharpness (`choi_correspondence_rank_ne_one_of_isEmpty`), nonsingularity necessity for
   vector-induced Choi matrices $C^s_\varphi$ (`vecChoi_choi_correspondence_iff_isUnit`), and
   linear bijectivity of $\varphi \mapsto C^S_\varphi$
   (`SatisfiesChoiCorrespondence.bijective_genChoi`).
3. **Paulsen–Shultz basis-induced Choi matrices (Theorem 2 & Repair)**: construction of
   $C_{\mathcal{B}}$, $[C_{\mathcal{B}}]$, $C_{\mathcal{B}}^T = C_{\mathcal{B}}^*$, and
   $M_{\mathcal{B}} = C_{\mathcal{B}} \circ C_{\mathcal{B}}^T$; the unconditional four-way
   characterization (`paulsenShultz_basis_tfae`) for bases $\mathcal{B}$ of $M_n(\mathbb{C})$
   linking the Paulsen–Shultz Choi correspondence to $M_{\mathcal{B}} = \mathrm{Ad}_s$ and
   bipartite basis tensor-sum decompositions; compiling counterexamples on $M_1(\mathbb{C})$ and
   non-abelian $M_2(\mathbb{C})$ refuting the unguarded pointwise ket-bra implication `(i) ⇒ (iv)`
   (`not_forall_paulsenShultz_basis_ketBra_fin2`, `not_forall_paulsenShultz_basis_tfae_fin2`,
   `exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra`,
   `exists_basis_fin2_paulsenShultzM_eq_adMap_isUnit_entry`); exact equivalence of `(iv)` with
   `IsCompleteOrderIso (paulsenShultzC B)`
   (`exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC`); and the sharp repaired four-way
   equivalence under `IsCompletelyPositive (paulsenShultzC B)`
   (`paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`). See `## Formalization Notes` for full
   details.

## Canonical Carriers

- **Matrix $C^*$-algebras and Choi isomorphism**: `CStarMatrix n n ℂ` (`TauCeti`),
  `CStarMatrix.stdBasis`, `CStarMatrix.choiMatrix`, `CStarMatrix.choiEquiv`,
  `CStarMatrix.blockNonUnitalStarAlgEquiv` (`PaperLib.Analysis.OperatorSpace.Choi`).
- **Bipartite state space & Schmidt rank**: `(n → ℂ) ⊗[ℂ] (n → ℂ)` and canonical tensor rank
  `TensorProduct.tmulRank ℂ (n → ℂ) (n → ℂ)`
  (`PaperLib.LinearAlgebra.PiTensorProduct.KruskalPermutation`).
- **Bases, matrix rank, and invertibility**: `Module.Basis`, `Matrix.rank`, `Matrix.det`, `IsUnit`
  (`Mathlib`).

## Module Layout

| File | Description |
|:--- |:--- |
| `Papers/arxiv_2206_09324/Defs.lean` | Core definitions (`tensorProd`, `ketBra`, `IsBlockPositive`, `IsCompletelyPositive`, `adMap`, `genChoi`, `basisSigma`, `basisChoi`, `SatisfiesChoiCorrespondence`, `IsCompleteOrderIso`, `matrixPairing`, `mapPairing`, `transposeDual`, `dualCone`, `stdUnitsBasis`, `paulsenShultzC`, `paulsenShultzMatrix`, `paulsenShultzCT`, `paulsenShultzM`). |
| `Papers/arxiv_2206_09324/TensorBridges.lean` | Tensor-product algebra, canonical `tensorToBlock` equivalence, `ketBra` algebra, `bipartiteCoordEquiv`/`bipartiteKetBra`/`bipartiteEnd`/`omegaVec`/`tildeVec`, de Pillis & Jamiołkowski theorems, CP cone closure, `adMap`/`vecChoi` identities, and `IsCompleteOrderIso` API. |
| `Papers/arxiv_2206_09324/MapDuality.lean` | Positive-cone self-duality of `matrixPairing`, adjoint properties of `transposeDual`, $\mathbb{CP}^\circ = \mathbb{CP}$ (`dualCone_completelyPositive`), and Paulsen–Shultz operator identities and bijectivity. |
| `Papers/arxiv_2206_09324/OrderIso.lean` | Cone-duality equivalences characterizing `IsCompleteOrderIso`, invertibility of `adMap s`, Kraus extreme-ray classification `isCompleteOrderIso_iff_exists_isUnit_adMap`, vector-Choi nonsingularity `vecChoi_choi_correspondence_iff_isUnit`, and bijectivity `SatisfiesChoiCorrespondence.bijective_genChoi`. |
| `Papers/arxiv_2206_09324/SchmidtRank.lean` | Sesquilinearity and flattened-rank formulas for `bipartiteKetBra`/`bipartiteEnd`, spectral factorization `exists_bipartiteKetBra_of_nonneg_of_rank_eq_one`, Schmidt-rank identities `tmulRank_tildeVec_eq_rank` and `tmulRank_sum_basis_tmul_eq_card_iff_linearIndependent`, and `choiMatrix_adMap_schmidt_tfae`. |
| `Papers/arxiv_2206_09324/MainTheorems.lean` | Theorem 1 (`choi_correspondence_tfae`, `choiMatrix_correspondence_tfae`, `choi_correspondence_unconditional_tfae`, `satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap`, `choi_correspondence_rank_ne_one_of_isEmpty`), Paulsen–Shultz duality (`paulsenShultzCT_eq_transposeDual`), unconditional & amended Theorem 2 (`paulsenShultz_basis_tfae`, `exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC`, `paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive`). |
| `Papers/arxiv_2206_09324/Witnesses.lean` | Compiling counterexamples refuting unguarded Theorem 2 `(i) ⇒ (iv)` (`not_forall_paulsenShultz_basis_ketBra_fin2`, `not_forall_paulsenShultz_basis_tfae_fin2`, etc.), non-redundancy of the amended hypothesis, and non-abelian $M_2(\mathbb{C})$ non-vacuity and singularity witnesses (`upperTriangularWitness`, `choi_correspondence_nonvacuity_fin2`). |

## Formalization Notes

### 1. Nonempty Index Dimension Convention in Theorem 1 (`main.tex:126,166,236–259`)

Throughout `main.tex`, $M_n$ denotes the algebra of $n \times n$ complex matrices for a positive
integer $n \ge 1$ (e.g., `main.tex:126,166`, and `m = 1, 2, ...` at `main.tex:147,244,246`). In
Lean, generalizing the index type to `{n : Type*} [Fintype n] [DecidableEq n]` permits the empty
index type (`IsEmpty n`, i.e., $n = 0$), for which the zero matrix $0 \in M_0(M_0(\mathbb{C}))$
satisfies the Choi correspondence vacuously while its flattened matrix has rank $0 \ne 1$ (proved in
`Papers.arxiv_2206_09324.choi_correspondence_rank_ne_one_of_isEmpty`). Accordingly:
- `Papers.arxiv_2206_09324.choi_correspondence_tfae` and
  `Papers.arxiv_2206_09324.choiMatrix_correspondence_tfae` include the standing `[Nonempty n]`
  typeclass hypothesis required for clause `(vi)` (`rank = 1`).
- `Papers.arxiv_2206_09324.choi_correspondence_unconditional_tfae` proves the remaining seven-way
  equivalence `(i) ⇔ (ii) ⇔ (iii) ⇔ (iv) ⇔ (v) ⇔ (vii) ⇔ (viii)` unconditionally for every
  `[Fintype n]`, and `Papers.arxiv_2206_09324.satisfiesChoiCorrespondence_iff_exists_isUnit_choiMatrix_adMap`
  proves the unconditional characterization $S$ satisfies the Choi correspondence $\iff S = C_{\mathrm{Ad}_s}$
  for some invertible $s$.

### 2. Pointwise Ket-Bra Basis Condition `(iv)` in Theorem 2 (`main.tex:322–342`)

#### Exact Source Location
- `main.tex` (`arXiv:2206.09324v1`), lines 322–325 (preceding deduction):
  > *"Therefore, the statement (3) holds for every $m=1,2,\dots$ if and only if
  > $M_{\mathcal{B}}=\operatorname{Ad}_s$ for a nonsingular $s\in M_n$ if and only if
  > $\sum_{i,j=1}^n b_{ij}\otimes b_{ij}=\sum_{i,j=1}^n |\xi_i\rangle\langle\xi_j|\otimes |\eta_i\rangle\langle\eta_j|$
  > for some bases $\{|\xi_i\rangle\}$ and $\{|\eta_i\rangle\}$ if and only if there exists a basis
  > $\{|\zeta_i\rangle\}$ such that $b_{ij}=|\zeta_i\rangle\langle\zeta_j|$ for each $i,j=1,2,\dots,n$."*
- `main.tex` (`arXiv:2206.09324v1`), lines 329–342 (**Theorem 2**, condition `(iv)`):
  > *"For a basis $\mathcal{B}=\{b_{ij}\}$ of $M_n$, the following are equivalent:*
  > *(i) $\phi: M_n\to M_m$ is completely positive if and only if $\mathrm{C}^{\mathcal{B}}_\phi\in M_n\otimes M_m$
  > is positive,*
  > *(ii) $M_{\mathcal{B}}=\operatorname{Ad}_s$ for a nonsingular matrix $s\in M_n$,*
  > *(iii) $M_{\mathcal{B}}=\operatorname{Ad}_s$ for a matrix $s\in M_n$,*
  > *(iv) there exists a basis $\{|\zeta_i\rangle\}$ of $\mathbb{C}^n$ such that
  > $b_{ij}=|\zeta_i\rangle\langle\zeta_j|$ for $i,j=1,2,\dots,n$."*

#### Mathematical Explanation of the Counterexample
For an ordered basis $\mathcal{B} = \{b_{ij}\}$ of $M_n(\mathbb{C})$, the Paulsen–Shultz operator
$M_{\mathcal{B}} : M_n(\mathbb{C}) \to M_n(\mathbb{C})$ has representing matrix
$[M_{\mathcal{B}}] = [C_{\mathcal{B}}][C_{\mathcal{B}}]^{\mathsf{T}}$ in the standard matrix-unit
basis $\{e_{ij}\}$, and its Choi matrix is
$C_{M_{\mathcal{B}}} = \Sigma_{\mathcal{B}} = \sum_{i,j} b_{ij} \otimes b_{ij}$.
Right-multiplying $[C_{\mathcal{B}}]$ by any **complex orthogonal matrix** $O \in O_{n^2}(\mathbb{C})$
($O O^{\mathsf{T}} = I_{n^2}$) produces a new basis $\mathcal{B}'$ of $M_n(\mathbb{C})$ with the
**exact same** seed tensor $\sum_{i,j} b'_{ij} \otimes b'_{ij} = \sum_{i,j} b_{ij} \otimes b_{ij}$
and the **exact same** operator $M_{\mathcal{B}'} = M_{\mathcal{B}}$, while destroying the
pointwise rank-one ket-bra structure $b'_{ij} = |\zeta_i\rangle\langle\zeta_j|$:

1. **Sign flip on $M_1(\mathbb{C})$**: Taking $b_{00} = -e_{00} = -1$ gives
   $b_{00} \otimes b_{00} = e_{00} \otimes e_{00}$ and $M_{\mathcal{B}} = \mathrm{Ad}_1 =
   \mathrm{id}$, so `(i)`, `(ii)`, and `(iii)` hold for all $m \ge 1$. However, for any
   $\zeta_0 \in \mathbb{C}^1$, $|\zeta_0\rangle\langle\zeta_0| = |\zeta_0|^2 \ge 0 \ne -1$, so
   `(iv)` fails.
2. **Permutation of standard matrix units on non-abelian $M_2(\mathbb{C})$**: Swapping the indices
   $(0, 0)$ and $(0, 1)$ in the standard matrix-unit basis $\{E_{00}, E_{01}, E_{10}, E_{11}\}$ of
   $M_2(\mathbb{C})$ merely reorders the sum $\sum_{i,j} b_{ij} \otimes b_{ij} = \sum_{i,j} E_{ij}
   \otimes E_{ij}$, so $M_{\mathcal{B}} = \mathrm{Ad}_1$ and `(i)–(iii)` hold for all $m \ge 1$.
   Yet $b_{00} = E_{01}$ is not even self-adjoint ($E_{01}^* = E_{10} \ne E_{01}$), whereas
   $|\zeta_0\rangle\langle\zeta_0|$ is always positive semidefinite and self-adjoint.
3. **Orthogonal rotation producing invertible full-rank basis elements on $M_2(\mathbb{C})$**:
   Setting $b_{00} = \frac{3}{5} E_{00} + \frac{4}{5} E_{11}$,
   $b_{11} = \frac{4}{5} E_{00} - \frac{3}{5} E_{11}$, $b_{01} = E_{01}$, and $b_{10} = E_{10}$
   defines a basis of $M_2(\mathbb{C})$ with $b_{00} \otimes b_{00} + b_{11} \otimes b_{11} =
   E_{00} \otimes E_{00} + E_{11} \otimes E_{11}$, so $M_{\mathcal{B}} = \mathrm{Ad}_1$ and
   `(i)–(iii)` hold, while $\det(b_{00}) = \frac{12}{25} \ne 0$ so $b_{00}$ has rank $2$ rather
   than rank $1$.

#### Compiling Lean Disproofs (`Papers/arxiv_2206_09324/Witnesses.lean`)
All original hypotheses (`B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)` together with `(i)`,
`(ii)`, and `(iii)`) are satisfied in each disproof (verified under standard Lean axioms only):
- `Papers.arxiv_2206_09324.exists_basis_fin1_paulsenShultzM_eq_adMap_not_ketBra`: negated unit
  basis on `Fin 1`.
- `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_not_ketBra`: swapped
  matrix-unit basis on non-abelian `Fin 2`.
- `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_ketBra_fin2`: direct negation of
  `(i) → (iv)` on `Fin 2`.
- `Papers.arxiv_2206_09324.not_forall_paulsenShultz_basis_tfae_fin2`: direct negation of the
  full four-way `List.TFAE` claimed in Theorem 2 on `Fin 2`.
- `Papers.arxiv_2206_09324.exists_basis_fin2_paulsenShultzM_eq_adMap_isUnit_entry`: $(3/5, 4/5)$
  orthogonal rotation on `Fin 2` with invertible rank-$2$ entry `B (0, 0)`.

#### Sharp Amended Theorems (`Papers/arxiv_2206_09324/MainTheorems.lean` & `Witnesses.lean`)
- **Unconditional four-way equivalence retaining line 323's bipartite tensor-sum condition**:
  `Papers.arxiv_2206_09324.paulsenShultz_basis_tfae` (and `paulsenShultz_family_tfae`) proves
  unconditionally for every `B : Module.Basis (n × n) ℂ (CStarMatrix n n ℂ)` that `(i)`, `(ii)`,
  `(iii)`, and $\sum_{i,j} b_{ij} \otimes b_{ij} = \sum_{i,j} |\xi_i\rangle\langle\xi_j| \otimes
  |\eta_i\rangle\langle\eta_j|$ are equivalent.
- **Unconditional sufficiency `(iv) ⇒ (i)`**:
  `Papers.arxiv_2206_09324.paulsenShultz_choi_correspondence_of_exists_basis_ketBra`.
- **Exact characterization of `(iv)`**:
  `Papers.arxiv_2206_09324.exists_basis_ketBra_iff_isCompleteOrderIso_paulsenShultzC` proves that
  `(iv)` holds if and only if the basis-change operator $C_{\mathcal{B}}$ is a complete order
  isomorphism (`IsCompleteOrderIso (paulsenShultzC B)`).
- **Sharp amended Theorem 2 under `IsCompletelyPositive (paulsenShultzC B)`**:
  `Papers.arxiv_2206_09324.paulsenShultz_basis_ketBra_tfae_of_isCompletelyPositive` proves that
  for any basis `B` with completely positive $C_{\mathcal{B}}$, all four conditions `(i)`, `(ii)`,
  `(iii)`, and `(iv)` are equivalent (via `paulsenShultzCT_eq_transposeDual`). Non-redundancy of
  `(i)–(iii)` under `IsCompletelyPositive (paulsenShultzC B)` is proved in
  `Papers.arxiv_2206_09324.exists_basis_fin2_isCompletelyPositive_paulsenShultzC_not_ketBra`
  using $\Phi(X) = X + \mathrm{Tr}(X) I_2$ on $M_2(\mathbb{C})$.
