# Harrison center and products of sums of powers (`arXiv:2210.03401v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Hua-Lin Huang, Lili Liao, Huajun Lu, and Chi Zhang, *Harrison center and products of sums of powers* (`arXiv:2210.03401v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

Notes on minor mathematical discrepancies and polynomial-scope refinements observed while formalizing Hua-Lin Huang, Lili Liao, Huajun Lu, and Chi Zhang, *Harrison center and products of sums of powers* (`arXiv:2210.03401v1`, `main.tex`).

### 1. Inhomogeneous Polynomial Scope in Remark 3.2 (after Theorem 3.1)

- **Location**: `main.tex`, lines 173–175 (Remark 3.2, immediately following Theorem 3.1 in `arXiv:2210.03401v1`).
- **Source statement**: Remark 3.2 states that nonexistence of nontrivial identities $(x_1^d + \cdots + x_n^d)(y_1^d + \cdots + y_n^d) = z_1^d + \cdots + z_n^d$ follows easily from Theorem 3.1 even when the $z_k$ are chosen as arbitrary polynomials in $k(x)[y]$.
- **Observation & counterexample**: When $z_k \in k(x)[y]$ is permitted to have a nonzero constant term in $k(x)$, the right-hand side $\sum_{k=1}^n z_k^d$ need not be homogeneous in $y$, and cross-terms between the degree-$0$ and positive-degree parts can cancel. For example, over $\mathbb{Q}$ with $(r, n, d) = (4, 4, 3)$, setting $S = x_1^3 + x_2^3 + x_3^3 + x_4^3 \in \mathbb{Q}(x)$ and $A = \frac{S}{6}(y_1^3 + y_2^3 + y_3^3 + y_4^3) \in \mathbb{Q}(x)[y]$ gives
  $$
    (A + 1)^3 + (A - 1)^3 + (-A)^3 + (-A)^3 = 6A = (x_1^3 + x_2^3 + x_3^3 + x_4^3)(y_1^3 + y_2^3 + y_3^3 + y_4^3).
  $$
  This explicit identity on canonical `MvPolynomial` and `FractionRing` carriers is formalized in `Papers.arxiv_2210_03401.exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat`.
- **Formalization**: Requiring every $z_j \in k(x)[y]$ to have zero constant term (`constantCoeff (z j) = 0`) ensures that the degree-$d$ homogeneous component of $z_j^d$ equals $(\mathrm{deg}_1(z_j))^d$, reducing directly to Theorem 3.1 (`Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`). The same reduction applies to affine-linear polynomials (`totalDegree ≤ 1`; `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`). Moreover, when $d$ is even and $k$ is a linearly ordered field, vanishing of the constant terms holds automatically (`Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`).

### 2. Inhomogeneous Polynomial Scope in Remark 3.6 (after Corollary 3.5)

- **Location**: `main.tex`, Remark 3.6 (immediately following Corollary 3.5 in `arXiv:2210.03401v1`).
- **Source statement**: Remark 3.6 states that Corollary 3.5 confirms Becker's conjecture for $r = s = 2$ and $d > 3$ (i.e., $2 \cdot 2 \le n$, equivalently $n > 3$) when each $z_k$ is assumed to be a polynomial in $y$ over $k(x)$.
- **Observation**: As in Remark 3.2, Corollary 3.5 is established for homogeneous linear forms $z_k$ in $y$, whereas arbitrary polynomials $z_k \in k(x)[y]$ may carry nonzero constant terms in $k(x)$ that interact with higher-degree terms upon raising to the $d$-th power.
- **Formalization**: We formalize the polynomial-in-$y$ equivalence and Becker bound $2 \cdot 2 \le n$ under the hypotheses where the linear-form reduction applies: vanishing constant terms (`Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero`, `Papers.arxiv_2210_03401.becker_two_two_of_constantCoeff_eq_zero`), affine-linear polynomials (`totalDegree ≤ 1`; `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_totalDegree_le_one`, `Papers.arxiv_2210_03401.becker_two_two_of_totalDegree_le_one`), and unrestricted polynomials in $k(x)[y]$ when $d$ is even over a linearly ordered field (`Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_even`, `Papers.arxiv_2210_03401.becker_two_two_of_even`). Unrestricted higher-degree inhomogeneous polynomials of odd degree or over non-ordered fields are not covered by the linear-form reduction.

## Source & Attribution

- **Title**: *Harrison center and products of sums of powers*
- **Author(s)**: Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang
- **Copyright**: Copyright © 2022 Hua-Lin Huang, Lili Liao, Huajun Lu, Chi Zhang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2210.03401 (`arXiv:2210.03401v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every formalizable compiled definition, proposition, theorem, and corollary in `main.tex` (up to `\end{document}`) is formalized inside `namespace Papers.arxiv_2210_03401`.
- All declarations depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Remark 3.2 (following Theorem 3.1)**: the informal remark asserts nonexistence for arbitrary polynomials $z_k \in k(x)[y]$ without restricting constant terms in $k(x)$. Allowing nonzero constant terms permits inhomogeneous cubic solutions such as $(x_1^3+x_2^3+x_3^3+x_4^3)(y_1^3+y_2^3+y_3^3+y_4^3) = z_1^3 + z_2^3 + z_3^3 + z_4^3$ over $\mathbb{Q}(x)$ (`Papers.arxiv_2210_03401.exists_inhomogeneous_sum_cubes_mul_sum_cubes_rat`). We formalize the repaired polynomial-argument theorems under vanishing constant coefficients (`Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`), affine-linear degree (`Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`), and even degree over linearly ordered fields (`Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`). See `## Formalization Notes`.
- **Remark 3.6 (following Corollary 3.5; Becker's conjecture for $r = s = 2$, $d > 3$)**: Corollary 3.5 covers homogeneous linear forms in $y$. The polynomial-in-$y$ claim ($2 \cdot 2 \le n$, i.e., $3 < n$) in Remark 3.6 is formalized for arbitrary polynomials in $k(x)[y]$ with vanishing constant terms (`Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_constantCoeff_eq_zero`, `Papers.arxiv_2210_03401.becker_two_two_of_constantCoeff_eq_zero`), affine-linear polynomials (`totalDegree ≤ 1`; `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_totalDegree_le_one`, `Papers.arxiv_2210_03401.becker_two_two_of_totalDegree_le_one`), and unrestricted polynomials in $k(x)[y]$ when $d$ is even over a linearly ordered field (`Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_even`, `Papers.arxiv_2210_03401.becker_two_two_of_even`). Unrestricted higher-degree inhomogeneous polynomials of odd degree or over non-ordered fields are not covered by the linear-form reduction. See `## Formalization Notes`.

## Module Inventory

### Reusable Library Extensions (`PaperLib.RingTheory.HarrisonCenter.*`)

- `PaperLib.RingTheory.HarrisonCenter.LinearSubst`: factorial invertibility bridge `HarrisonCenter.isUnit_factorial_iff_ringChar`, characteristic preservation across `MvPolynomial` and `FractionRing`, `GL(σ, R)` linear substitutions (`MvPolynomial.linearSubstGLEquiv`), Hessian congruence chain rule, variable-removal nondegeneracy `MvPolynomial.IsNondegenerateForm`, and linear independence of first partial derivatives.
- `PaperLib.RingTheory.HarrisonCenter.Multilinear`: Harrison center `MultilinearMap.harrisonCenter` of a symmetric $d$-multilinear map ($d \ge 3$), slot mobility, commutativity under nondegeneracy, `MultilinearMap.IsOrthogonalSubmodules`, and the bijection between complete sets of orthogonal idempotents and orthogonal internal direct sum decompositions (`MultilinearMap.orthogonalIdempotentsEquivSubmodules`, `MultilinearMap.harrisonCenterPiAlgEquiv`).
- `PaperLib.RingTheory.HarrisonCenter.Polynomial`: polar symmetric $d$-linear form `MvPolynomial.polarForm`, Hessian Harrison center `MvPolynomial.harrisonCenter`, algebra equivalence `MvPolynomial.harrisonCenterAlgEquiv`, `GL(σ, R)` and renaming transport, diagonal form center identification `MvPolynomial.harrisonCenterDiagonalAlgEquiv`, and idempotent substitution collapse.
- `PaperLib.RingTheory.HarrisonCenter.Projection`: diagonal coordinate projection matrices `MvPolynomial.projDiagMatrix`, variable restriction `MvPolynomial.restrictedSubform`, and isometric invariance of the Fischer pairing and polar form.
- `PaperLib.RingTheory.HarrisonCenter.Decomposition`: `MvPolynomial.IsDirectSumDecomp`, `MvPolynomial.IsUnorderedDirectSumDecomp`, `MvPolynomial.IsDecomposableForm`, `MvPolynomial.IsIndecomposableForm`, `MvPolynomial.IsDiagonalizableForm`, and Harrison's bijections between direct sum decompositions and complete families / finite sets of nonzero orthogonal idempotents in $Z(f)$.
- `PaperLib.RingTheory.HarrisonCenter.Indecomposable`: indecomposability of rank-one linear-form powers `C c * linearForm v ^ d`, the equivalence between indecomposability of $f \circ E$ and primitivity of $E \in Z(f)$, existence of indecomposable direct sum decompositions, and uniqueness up to permutation (`MvPolynomial.directSumDecomp_unique_of_indecomposable_fin`).
- `PaperLib.RingTheory.HarrisonCenter.Diagonalizability`: nondegeneracy of restricted summands, the product center algebra isomorphism $Z(f) \simeqₐ[k] \prod_a Z(\tilde{g}_a)$ (`MvPolynomial.harrisonCenterDirectSumAlgEquiv`), Harrison's diagonalizability criterion $f \text{ diagonalizable} \iff Z(f) \simeqₐ[k] k^\sigma$ (`MvPolynomial.isDiagonalizableForm_iff_nonempty_harrisonCenter_algEquiv_pi`), and binary cubic witnesses over $\mathbb{Q}$.

### Paper Formalization (`Papers.arxiv_2210_03401`)

- `Papers.arxiv_2210_03401.LinearFormPowers`: nonvanishing and absence of $d$-th roots for $\sum_{i=1}^r x_i^d$ in $k[x]$ and $k(x)$ when $d > 2$, $r > 1$, and $\mathrm{char}(k) = 0$ or $\mathrm{char}(k) > d$; degree-1 homogeneous characterization; $\mathrm{GL}_n(k(x))$ and $(n+1)$-term normal forms; linear independence of $(d-2)$-th powers for $(n, d) \neq (2, 3)$ and failure at $(n, d) = (2, 3)$ (Remark 3.4); polynomial reductions and inhomogeneous cubic counterexample.
- `Papers.arxiv_2210_03401.OneMoreCenter`: explicit Hessian entries, nondegeneracy, coordinate-projector idempotents when $a_{i_0} = 0$, and scalar rigidity $Z(\sum_{i=1}^n y_i^d + (\sum_{i=1}^n a_i y_i)^d) \simeqₐ[F] F$ when $(n, d) \neq (2, 3)$, plus sharpness witnesses at $(n, d) = (2, 3)$ (Remark 3.4) and $a_0 = 0$.
- `Papers.arxiv_2210_03401.MainResults`:
  - Proposition 2.1 (items (1)–(5)): `Papers.arxiv_2210_03401.harrisonCenter_product_of_isDirectSumDecomp` and `Papers.arxiv_2210_03401.harrisonCenter_structure_proposition`.
  - Theorem 3.1: `Papers.arxiv_2210_03401.product_sum_powers_iff_eq_one`.
  - Remark 3.2 (following Theorem 3.1): `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_constantCoeff_eq_zero`, `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_totalDegree_le_one`, and `Papers.arxiv_2210_03401.product_sum_powers_polynomial_iff_eq_one_of_even`.
  - Theorem 3.3: `Papers.arxiv_2210_03401.product_sum_powers_succ_impossible`.
  - Corollary 3.5 and Remark 3.6 (Becker's conjecture): `Papers.arxiv_2210_03401.product_sum_powers_two_iff_three_lt`, `Papers.arxiv_2210_03401.product_sum_powers_two_polynomial_iff_of_*`, and `Papers.arxiv_2210_03401.becker_two_two_of_*`.
  - Joint non-vacuity witnesses over $\mathbb{Q}$: `Papers.arxiv_2210_03401.exists_harrisonCenter_structure_witness_rat`, `Papers.arxiv_2210_03401.exists_product_sum_powers_witness_rat`, `Papers.arxiv_2210_03401.exists_product_sum_powers_two_witness_rat`, and `Papers.arxiv_2210_03401.exists_product_sum_powers_two_polynomial_witness_rat`.

## Building

```bash
lake build
```
