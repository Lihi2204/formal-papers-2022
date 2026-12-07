# Formalization of *About Code Equivalence -- a Geometric Approach* (`arXiv:2202.02086v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *About Code Equivalence -- a Geometric Approach*
- **Author(s)**: Iliya Bouyukliev, Stefka Bouyuklieva
- **Copyright**: Copyright © 2022 Iliya Bouyukliev, Stefka Bouyuklieva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02086 (`arXiv:2202.02086v1`); arXiv cs.DM (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, constructions, lemmas, propositions,
theorems, remarks, and worked examples in Sections 2–4 of `main.tex`
(`arXiv:2202.02086v1`), proved entirely **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with no external axiomatized theorems or conjectures.

Section 4 (`Table 1`, `main.tex` lines 456–498) additionally reports empirical C++ runtime benchmarks
comparing the `CESIMPG` and `LCequivalence` implementations on random codes; those timing tables
are experimental measurements outside the scope of mathematical formalization, whereas Section 4's
mathematical observation on deleting all-ones rows from $\mathcal{N}(A_G)$ is formalized in
`ShortenedExamples.lean`.

Several statements in the source text omit hypotheses or contain typographical slips (e.g., the
simplex code weight $\theta(k-1,q)/2$, the $k \ge 3$ hypothesis in $\mathrm{Aut}_k \cong
\mathrm{P\Gamma L}_k(q)$ and Theorem 2, the $\rho$ and $D$ factors in $T_\pi G_1 = G_2 P$, the
dimension of $A_k^T G$, the decomposability assumption in $|\mathrm{Aut}(C_1)| = (q - 1)|H_1|$,
and the swapped matrix equation in Example 1); each is documented with a compiling Lean
counterexample and sharp repair in [Formalization Notes](#formalization-notes).

## Module Map

| Module | Source section | Key formalized contents |
| :--- | :--- | :--- |
| [`Preliminaries.lean`](Papers/arxiv_2202_02086/Preliminaries.lean) | Sec. 2 & 2.1 | `[n, k, d]_q` codes (`IsQaryCode`), `IsFullRankGenerator`, elementary transformations (`ElementaryCodeStep`, `IsSeqCodeEquivalent`), `TauCeti.semilinearAut` / `monomialAut` characterizations, generator-matrix equations |
| [`GaloisGeometry.lean`](Papers/arxiv_2202_02086/GaloisGeometry.lean) | Sec. 2.2 | `PG`, projective subspaces and hyperplanes `projHyperplane`, collineations, Fundamental Theorem (`fundamentalTheoremOfGaloisGeometry`), `PGammaL`, projective equivalence |
| [`MultisetCodes.lean`](Papers/arxiv_2202_02086/MultisetCodes.lean) | Sec. 2.3 | `TauCeti.qarySimplexLength` / `card_pg_eq_qarySimplexLength`, normalized coordinate vectors & lexicographic order `lexProjEquiv`, `charVec` / `codeCharVec`, `codeOfMultiset` minimum distance, Dodunekov–Simonis correspondence, column restoration |
| [`SimplexCode.lean`](Papers/arxiv_2202_02086/SimplexCode.lean) | Sec. 3.1 | Simplex generator matrix `simplexGenMatrix`, code `simplexLinearCode`, constant weight $q^{k-1}$, `erratum_simplexCode_weight_ne_half_theta` |
| [`SimplexIncidence.lean`](Papers/arxiv_2202_02086/SimplexIncidence.lean) | Sec. 3.1 | Gram matrix `simplexGramMatrix`, normalized binary matrix `normalizeMatrix`, `matrixColAutGroup`, `pGammaLMulEquivSimplexIncidenceAut` ($k \ge 3$), `simplexIncidenceAut_dim_two_eq_top`, `erratum_autSimplexIncidence_ne_pGammaL_dim_two` |
| [`IncidenceEquivalence.lean`](Papers/arxiv_2202_02086/IncidenceEquivalence.lean) | Sec. 3.1 | Theorem 2 (`theorem_two_projectiveCodes_equivalent_iff_orbit`) & $k = 2$ counterexample, repaired `exists_semilinearMatrix_eq_of_projEquiv` & counterexample, augmented matrices `augmentedIncidenceBinMatrix` / `augmentedIncidenceMatrix` (CEIMPG & Remark 1) |
| [`ShortenedIncidence.lean`](Papers/arxiv_2202_02086/ShortenedIncidence.lean) | Sec. 3.2 | Shortened matrix `shortenedSimplexMatrix`, systematic reduction `IsSystematicMatrix`, Theorem 3 (`theorem_three_not_isSeqCodeEquivalent_of_not_matrixIsomorphic`), Case (1) & Case (2) of CESIMPG, divisibility `(q - 1)|H₁| ∣ |Aut_mon(C₁)|` |
| [`ShortenedExamples.lean`](Papers/arxiv_2202_02086/ShortenedExamples.lean) | Sec. 3.2 & 4 | `IsIndecomposableCode` order sharpness & counterexample, Example 1 (`ex1_props`) & swapped-equation note, Remark 2 composite-field criterion (`remark_two_systematic_semilinear_iff`) & cyclic `RingAut`, Section 4 row-removal invariance |
| [`../arxiv-2202.02086.lean`](Papers/arxiv_2202_02086/) | Entry point | Re-exports all eight modules |
| [Formalization Notes](#formalization-notes) | — | Statement discrepancies, repaired versions, and verified Lean counterexamples |

## Formalization Notes

All references below refer to the compiled LaTeX source `main.tex`
of Iliya Bouyukliev and Stefka Bouyuklieva, *"About Code Equivalence -- a Geometric Approach"*
(`arXiv:2202.02086v1`). Each discrepancy is witnessed by a compiling theorem proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on genuine carriers satisfying
the standing hypotheses of the paper.

### 1. Simplex code parameters and codeword weight (`main.tex` line 318)

- **Source text**: Line 318 states that $G_{q,k}$ *"generates a $q$-ary linear code of dimension
  $\theta(k-1,q)$ and dimension $k$"* and that *"all nonzero codewords of $\mathcal{S}_{q,k}$ have
  weight $\theta(k-1,q)/2$."*
- **Mathematical discrepancy and repair**: The first parameter $\theta(k-1, q)$ is the code length,
  not the dimension, and for $k \ge 1$ every nonzero codeword of $\mathcal{S}_{q,k}$ has exact
  Hamming weight $q^{k-1}$ rather than $\theta(k-1, q)/2$. Both the repaired $[\theta(k-1, q), k,
  q^{k-1}]_q$ theorem and an explicit counterexample on $\mathcal{S}_{3,2}$ (where $\theta(1,3)/2 =
  2 \ne 3$) are formalized in `Papers/arxiv_2202_02086/SimplexCode.lean`:
  - `hammingNorm_eq_of_mem_simplexLinearCode`, `isQaryCode_simplexLinearCode`
  - `erratum_simplexCode_weight_ne_half_theta`

### 2. Omitted dimension hypothesis $k \ge 3$ in $\mathrm{Aut}_k \cong \mathrm{P\Gamma L}_k(q)$ and Theorem 2 (`main.tex` lines 323, 329–331)

- **Source text**: Definition 4 (line 213) defines collineations on $\mathrm{PG}(n, q)$ for $n \ge 2$
  (vector-space dimension $k = n + 1 \ge 3$), whereas Section 3.1 asserts $\mathrm{Aut}_k \cong
  \mathrm{P\Gamma L}_k(q)$ (line 323) and Theorem 2 (lines 329–331) for $[n, k]_q$ codes without
  explicitly requiring $k \ge 3$.
- **Mathematical discrepancy and repair**: When $k = 2$, every row of $\mathcal{N}(A_2)$ has a
  unique zero entry, so $\mathrm{Aut}_2 = S_{q+1}$ (`simplexIncidenceAut_dim_two_eq_top`). Over
  $\mathbb{F}_5$, $|\mathrm{Aut}_2| = |S_6| = 720$ while $|\mathrm{P\Gamma L}_2(5)| \le 625$, so the
  two groups are not isomorphic. Likewise, over $\mathbb{F}_7$ the projective $[4, 2]_7$ codes
  generated by $G_1 = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & 2 \end{pmatrix}$ and
  $G_2 = \begin{pmatrix} 0 & 1 & 1 & 1 \\ 1 & 0 & 1 & 3 \end{pmatrix}$ have characteristic vectors
  in the same $\mathrm{Aut}_2$-orbit while remaining inequivalent. Both results hold once $k \ge 3$
  is included:
  - `pGammaLMulEquivSimplexIncidenceAut`, `simplexIncidenceAut_dim_two_eq_top`,
    `erratum_autSimplexIncidence_ne_pGammaL_dim_two` (`SimplexIncidence.lean`)
  - `theorem_two_projectiveCodes_equivalent_iff_orbit`, `erratum_theorem_two_false_dim_two`
    (`IncidenceEquivalence.lean`)

### 3. Omitted field automorphism $\rho$ and diagonal scaling $D$ in $T_\pi G_1 = G_2 P$ (`main.tex` line 340)

- **Source text**: Line 340 asserts that for projectively equivalent point sets $M_1, M_2$ with
  normalized generator matrices $G_1 = G_{M_1}$ and $G_2 = G_{M_2}$, there exist $T_\pi \in
  \mathrm{PGL}(k, q)$ and a permutation matrix $P$ such that $T_\pi G_1 = G_2 P$.
- **Mathematical discrepancy and repair**: In general a collineation in $\mathrm{P\Gamma L}_k(q)$
  contributes a field automorphism $\rho \in \mathrm{Aut}(\mathbb{F}_q)$, and multiplying
  normalized columns by $T_\pi$ does not preserve first-nonzero-coordinate normalization, requiring
  an invertible diagonal matrix $D$ in $T_\pi \rho(G_1) = G_2 P D$. Even over the prime field
  $\mathbb{F}_5$ in dimension $k = 3$, the normalized $[4, 3]_5$ matrices
  $G_1 = [I_3 \mid (1,1,1)^T]$ and $G_2 = [I_3 \mid (1,2,3)^T]$ represent projectively equivalent
  point sets, yet no $T_\pi \in \mathrm{GL}_3(\mathbb{F}_5)$ and $\sigma \in S_4$ satisfy
  $T_\pi G_1 = G_2 P_\sigma$:
  - `exists_semilinearMatrix_eq_of_projEquiv`, `erratum_projEquiv_matrix_without_diag_false`
    (`IncidenceEquivalence.lean`)

### 4. Matrix formula $A_G = A_k^T G$ and non-projective column correspondence (`main.tex` line 358)

- **Source text**: Line 358 writes $A_G = A_k^T G$ and states that $\mathcal{N}(A_G)$ is obtained by
  taking the columns of $\mathcal{N}(A_k)$ corresponding to nonzero coordinates of $\chi(C, G)$.
- **Mathematical discrepancy and repair**: Because $A_k^T$ is $\theta(k-1,q) \times \theta(k-1,q)$
  and $G$ is $k \times n$ with $\theta(k-1, q) > k$ for all $k \ge 2$, the product $A_k^T G$ is
  dimensionally undefined; the intended matrix is $A_G = G_{q,k}^T G$. Furthermore, $\mathcal{N}(A_G)$
  matches the $\chi(C, G)$-support submatrix of $\mathcal{N}(A_k)$ up to column bijection for
  projective full-length codes, whereas for non-projective systematic full-length codes such as
  $G = [I_3 \mid (1, 0, 0)^T]$ over $\mathbb{F}_2$ ($k = 3, n = 4$, where the first and fourth
  columns represent the same point in $\mathrm{PG}(2, 2)$), the support of $\chi(C, G)$ has size
  $3 < 4 = n$, strictly fewer than the $n$ columns of $\mathcal{N}(A_G)$:
  - `shortenedSimplexMatrix`, `erratum_simplexGramTranspose_mul_dim_mismatch`,
    `normalizeMatrix_shortenedSimplexMatrix_eq_submatrix`,
    `erratum_shortened_support_cols_card_ne_nonprojective` (`ShortenedIncidence.lean`)

### 5. Order formula $|\mathrm{Aut}(C_1)| = (q - 1)|H_1|$ in Case (2) (`main.tex` line 395)

- **Source text**: Line 395 states that if every generator $\tau_i$ of $H_1 =
  \mathrm{Aut}(\mathcal{N}(A_{G_1}))$ lifts to an equation $Q_i G_1 = G_1 P_{\tau_i} D_i$, then
  the order of $\mathrm{Aut}(C_1)$ equals $(q - 1)|H_1|$.
- **Mathematical discrepancy and repair**: In general, lifting all of $H_1$ establishes only the
  divisibility $(q - 1)|H_1| \mid |\mathrm{Aut}_{\mathrm{mon}}(C_1)|$; equality holds over prime
  fields when $C_1$ is indecomposable (`IsIndecomposableCode`). For decomposable projective codes
  such as $G_1 = I_3$ over $\mathbb{F}_3$, every permutation in $H_1 = S_3$ lifts to $C_1$, yet
  $(q - 1)|H_1| = 12 \ne 48 = |\mathrm{Aut}(C_1)|$:
  - `card_sub_one_mul_card_H1_dvd_card_monomialAut` (`ShortenedIncidence.lean`)
  - `card_monomialAut_eq_of_isIndecomposable`, `card_semilinearAut_zmod_eq_of_isIndecomposable`,
    `erratum_case_two_order_formula_false` (`ShortenedExamples.lean`)

### 6. Swapped generator matrices in Example 1 (`main.tex` line 412)

- **Source text**: Line 412 writes the matrix equation for Example 1 as
  $Q G_1 = G_2 P_\sigma \mathrm{diag}(\lambda_1, \dots, \lambda_6)$ with $\sigma = (2\ 3\ 4)$ (in
  1-based indexing).
- **Mathematical discrepancy and repair**: Any solution $(Q, \lambda)$ to $Q G_1 = G_2 P_\sigma
  \mathrm{diag}(\lambda_1, \dots, \lambda_6)$ must have its second diagonal entry vanish
  ($\lambda_2 = 0$ in 1-based indexing, i.e., `lam 1 = 0` in 0-based `Fin 6` indexing), so no
  invertible diagonal matrix solves that swapped equation. The linear system displayed at lines
  414–428, the family $p(1,2,1,2,1,2)$ at line 429, and the matrix $Q$ at line 430 solve Eq.
  (`BB:equ`), $Q G_2 = G_1 P_\sigma \mathrm{diag}(\lambda_1, \dots, \lambda_6)$:
  - `ex1_props`, `erratum_example1_swapped_equation_false` (`ShortenedExamples.lean`)
