# Construction and Linearity of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-Linear Generalized Hadamard Codes (`arXiv:2203.15657v1`)

Lean 4 formalization of **Dipak K. Bhunia, Cristina Fernández-Córdoba, and Mercè Villanueva**, *"Construction and Linearity of $\mathbb{Z}_p\mathbb{Z}_{p^2}$-Linear Generalized Hadamard Codes"* (`arXiv:2203.15657v1`).

## Formalization Notes

The notes below record one mathematical statement discrepancy identified in the compiled source
`main.tex` (`arXiv:2203.15657v1`), together with a formal Lean
counterexample and sharp amended statements proved in `Papers/arxiv_2203_15657/PuncturedCodes.lean`.

---

### 1. Minimum Distance of the Punctured Code $H_2 = \Phi(\mathcal{H}_2)$

- **Source location**: `main.tex`, Section 3, Remark
  , lines 471–473 (`arXiv:2203.15657v1`).
- **Note**:
  Remark  considers $\mathcal{H} = \mathcal{H}_p^{t_1, t_2}$ of type
  $(\alpha_1, \alpha_2; t_1, t_2)$ with $t_1, t_2 \ge 1$ and $p$ prime, and its punctured code
  $\mathcal{H}_2$ obtained by deleting the first $\alpha_1$ coordinates over $\mathbb{Z}_p$,
  stating that $H_2 = \Phi(\mathcal{H}_2)$ has minimum distance $(p - 1)\alpha_2$.
  1. Because the first row of $A_p^{t_1, t_2}$ is $(\mathbf{1} \mid \mathbf{p})$ and the second
     row has entries in $\{0, \dots, p - 1\}$ on the left $\alpha_1$ coordinates, subtracting $p$
     times the second row from the first row produces a nonzero codeword
     $\mathbf{w} = \mathbf{r}_0 - p \mathbf{r}_1 \in \mathcal{H}_p^{t_1, t_2}$ whose left part is
     $\mathbf{w}_1 = \mathbf{1} \in \mathbb{Z}_p^{\alpha_1}$ (of Hamming weight $\alpha_1 =
     p^{t_1 + t_2 - 1}$) and whose homogeneous weight in $\mathcal{H}_p^{t_1, t_2}$ is
     $(p - 1) p^{2t_1 + t_2 - 2}$. Whenever $p \ge 3$ or $t_1 \ge 2$, the right part
     $\mathbf{w}_2 \in \mathcal{H}_2$ is nonzero, so $\Phi(\mathbf{w}_2) \in H_2 \setminus \{0\}$
     has Hamming weight
     $$\mathrm{wt}_{\mathrm{H}}(\Phi(\mathbf{w}_2)) = \mathrm{wt}^*(\mathbf{w}) - \alpha_1 =
       (p - 1)\alpha_2 - p^{t_1 + t_2 - 2} < (p - 1)\alpha_2.$$
     For instance, at $(p, t_1, t_2) = (3, 1, 1)$ (where $\alpha_1 = 3$ and $\alpha_2 = 2$), the
     codeword $\Phi(1, 2) = (0, 1, 2, 0, 2, 1) \in H_2$ has Hamming weight $4$, whereas
     $\Phi((3, 3) - 3(1, 2)) = \Phi(0, 6) = (0, 0, 0, 2, 2, 2) \in H_2$ has Hamming weight
     $3 < 4 = (3 - 1) \cdot 2$.
  2. The formula $d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2$ holds if and only if $(p, t_1) = (2, 1)$
     (with $t_2 \ge 1$), where $\mathbf{r}_0 - 2\mathbf{r}_1$ vanishes on the right block.
  *(Minor typographical note: on line 550 in Section 5, Example 1 begins with an extraneous
  character `"z "` before `"Let \cH_3^{1,1}"`.)*
- **Formal counterexamples**:
  - `Papers.arxiv_2203_15657.remark2_counterexample_H3_11` (concrete disproof for
    $(p, t_1, t_2) = (3, 1, 1)$ showing `Set.hammingMinDist (ghRightLinearCode 3 1 1) = 3` and
    `Set.hammingMinDist (ghRightLinearCode 3 1 1) ≠ (3 - 1) * alpha2 3 1 1`).
  - `Papers.arxiv_2203_15657.not_hammingMinDist_ghRightLinearCode_eq_remark2` (general disproof
    for all primes $p$ and $t_1, t_2 \ge 1$ with $3 \le p$ or $2 \le t_1$).
- **Amended statements**:
  - `Papers.arxiv_2203_15657.hammingMinDist_ghRightLinearCode_ge`: proves the universal lower
    bound $(p - 1)\alpha_2(p, t_1, t_2) - p^{t_1 + t_2 - 2} \le d_{\mathrm{H}}(H_2)$ for all
    primes $p$ and $t_1, t_2 \ge 1$.
  - `Papers.arxiv_2203_15657.hammingMinDist_ghRightLinearCode_eq`: proves the exact formula
    $d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2(p, t_1, t_2) - p^{t_1 + t_2 - 2}$ for all primes $p$
    and $t_1, t_2 \ge 1$ with $3 \le p$ or $2 \le t_1$.
  - `Papers.arxiv_2203_15657.hammingMinDist_ghRightLinearCode_two_one`: proves
    $d_{\mathrm{H}}(H_2) = (2 - 1)\alpha_2(2, 1, t_2)$ in the boundary case $(p, t_1) = (2, 1)$.

## Source & Attribution

- **Title**: *Construction and Linearity of Z_pZ_{p^2}-Linear Generalized Hadamard Codes*
- **Author(s)**: Dipak K. Bhunia, Cristina Fernández-Córdoba, Mercè Villanueva
- **Copyright**: Copyright © 2022 Dipak K. Bhunia, Cristina Fernández-Córdoba, Mercè Villanueva (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.15657 (`arXiv:2203.15657`, version `arXiv:2203.15657v1`); arXiv cs.IT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, and worked example in `arXiv:2203.15657v1` (Sections 1–6) is formalized in Lean 4 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems and no conditional conjecture hypotheses.

- All paper-specific constructions and theorems live inside `namespace Papers.arxiv_2203_15657`.
- **Section 2**: Carlet's $p$-ary Gray map $\phi \colon \mathbb{Z}_{p^2} \to \mathbb{Z}_p^p$, its mixed-alphabet extension $\Phi \colon \mathbb{Z}_p^{\alpha_1} \times \mathbb{Z}_{p^2}^{\alpha_2} \to \mathbb{Z}_p^{\alpha_1 + p\alpha_2}$, the carry operation $\odot_p$, Lemma , Corollaries , , , , Propositions  and , homogeneous weight/metric isometry, and distance invariance (`Papers/arxiv_2203_15657/GrayMap.lean`).
- **Section 3**: Recursive generator matrices $A_p^{t_1, t_2}$, additive type $(\alpha_1, \alpha_2; t_1, t_2)$ (`hasCodeType_ghAdditiveCode`, Proposition ), Theorem  (`isZpZp2AdditiveGHCodeOfType_one_one`), Theorem  (`isZpZp2AdditiveGHCodeOfType_ghAdditiveCode`), length-$p^t$ parameter formulas (`params_of_ghLinearCode_length_eq_pow`, Proposition on p. 6), punctured codes $\mathcal{H}_1$ and $H_2$, minimum distances, and Examples , , $H_3^{1, 2}$, and $H_3^{2, 1}$.
  - *Formalization repair*: Section 3 Remark  states $d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2$ for all $t_1, t_2 \ge 1$ and $p$ prime. In `Papers/arxiv_2203_15657/PuncturedCodes.lean`, we prove the exact minimum distance $d_{\mathrm{H}}(H_2) = (p - 1)\alpha_2 - p^{t_1 + t_2 - 2}$ whenever $p \ge 3$ or $t_1 \ge 2$ (`hammingMinDist_ghRightLinearCode_eq`), exhibit the concrete counterexample $d_{\mathrm{H}}(H_2) = 3 \neq 4$ at $(p, t_1, t_2) = (3, 1, 1)$ (`remark2_counterexample_H3_11`), and prove $d_{\mathrm{H}}(H_2) = (2 - 1)\alpha_2$ in the surviving boundary case $(p, t_1) = (2, 1)$ (`hammingMinDist_ghRightLinearCode_two_one`). See `## Formalization Notes`.
- **Section 4**: Proposition  (`prop_case11`), Theorem  (`theorem_equiv_ghLinearCodeWith`), and the $9$ equivalent starting matrices for $p = 3$ (`example_section4_S`).
- **Section 5**: Exact translation kernel and kernel dimension $k(H_p^{t_1, t_2}) = t_1 + t_2$ (`codeKernelDim_ghLinearCode`), Theorem  proving non-linearity of $H_p^{t_1, t_2}$ for all $p \ge 3$ prime and $t_1, t_2 \ge 1$ (`not_isLinearCode_ghLinearCode`), explicit non-linearity witness for $H_3^{1, 1}$ (`example_H3_11_nonlinear_witness`), and the length-$p^5$ and length-$p^6$ families (`ghLinearCode_len5_nonlinear`, `ghLinearCode_len6_nonlinear`).
- **Section 6**: Invariance of rank $r(C)$ and kernel dimension $k(C)$ under monomial and permutation equivalence, pairwise non-equivalence of same-length codes $H_p^{t_1, t_2}$ (`ghLinearCode_not_monomialEquiv_of_ne`, `ghLinearCode_not_permEquiv_of_ne`), exact parameters $(r, k) = (4, 2)$ for $H_3^{1, 1}$ vs. $(3, 3)$ for the $(0, 3; 1, 1)$ $\mathbb{Z}_9$-linear GH code (`example_H3_11_rank_and_kernelDim`, `example_z9_0_3_1_1_not_equiv_H3_11`), and all $\mathbb{Z}_3\mathbb{Z}_9$-linear GH entries of Table  for $2 \le t \le 8$ (`table1_ternary_types_and_kernelDims`). Note that the paper's general comparison remarks for $p = 5, 7$ and $\mathbb{Z}_{3^s}$ codes are described as computational observations rather than formal theorems.

## Module Map

- `PaperLib/InformationTheory/Coding/GeneralizedHadamard/Basic.lean`: generalized Hadamard matrices $H(p, \lambda)$ over $\mathbb{Z}_p$, normalization, generated codes $C_H$, permutation equivalence, cardinality $pn$, and minimum Hamming distance $(p - 1)\lambda$.
- `PaperLib/InformationTheory/Coding/GeneralizedHadamard/GrayMap.lean`: Carlet's $p$-ary Gray map $\phi$, carry $\odot_p$, mixed-alphabet Gray map $\Phi$, homogeneous weight/metric, isometry, and distance invariance.
- `PaperLib/InformationTheory/Coding/GeneralizedHadamard/Kernel.lean`: unbundled code linearity, linear span rank $r(C)$, translation kernel $\mathrm{K}(C)$, kernel dimension $k(C)$, inequality $k(C) \le r(C)$, and equivalence invariance.
- `Papers/arxiv_2203_15657/Defs.lean`: parameter formulas $\alpha_1, \alpha_2$, parameter recovery, mixed-alphabet code predicates, and valid generator tuples.
- `Papers/arxiv_2203_15657/GrayMap.lean`: Section 2 Gray map identities and homogeneous isometry specialized to mixed words.
- `Papers/arxiv_2203_15657/GeneratorMatrix.lean`: recursive generator matrices $A_{p, a}^{t_1, t_2}$ and $A_p^{t_1, t_2}$.
- `Papers/arxiv_2203_15657/MatrixSteps.lean`: `liftMulP` algebra and entrywise generator-matrix recurrences.
- `Papers/arxiv_2203_15657/RowCombinations.lean`: generated codes, punctured codes, and surjective row-combination homomorphisms.
- `Papers/arxiv_2203_15657/AdditiveType.lean`: row-combination injectivity, row orders $p$ and $p^2$, and Proposition .
- `Papers/arxiv_2203_15657/Construction.lean`: uniform coordinate frequencies, core generalized Hadamard matrix, Theorem , Theorem , and length-$p^t$ parameter formula.
- `Papers/arxiv_2203_15657/PuncturedCodes.lean`: punctured codes $\mathcal{H}_1$ and $H_2$, exact minimum distance of $H_2$, and counterexample/repair for .
- `Papers/arxiv_2203_15657/Equivalence.lean`: Proposition  and Theorem  on permutation equivalence for valid generator tuples.
- `Papers/arxiv_2203_15657/LinearityAndKernel.lean`: kernel dimension $k = t_1 + t_2$, Theorem  (non-linearity for $p \ge 3$), length-$p^5$/$p^6$ families, and pairwise non-equivalence.
- `Papers/arxiv_2203_15657/Examples.lean`: concrete worked examples in Sections 3–6 and Table  verification for $2 \le t \le 8$.
- `Papers/arxiv_2203_15657.lean`: root umbrella module re-exporting all paper modules.
