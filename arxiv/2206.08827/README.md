# The Image of Polynomials and Waring Type Problems on Upper Triangular Matrix Algebras

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *The image of polynomials and Waring type problems on upper triangular matrix algebras* by Saikat Panja and Sachchidanand Prasad (`arXiv:2206.08827`, Journal of Algebra, 2023).

## Formalization Notes

This section records mathematical discrepancies identified in the compiled LaTeX source of Saikat Panja and Sachchidanand Prasad, *The image of polynomials and Waring type problems on upper triangular matrix algebras* (`arXiv:2206.08827`, Journal of Algebra, 2023, DOI `10.1016/j.jalgebra.2023.04.027`), together with machine-checked counterexamples and verified repairs in `Papers/arxiv_2206_08827/`.

### 1. Word map density hypothesis (Theorem 6.1, `sec_group_map.tex`, lines 5–7)

- **Compiled claim**: "Let $w \in F_n$ be a word which is not a group law. Then $w(T_m(K)^\times)$ is dense in $T_m(K)^\times$. Furthermore, for $B$ a Borel subgroup of $GL_m(K)$ we have that $w(B)$ is Zariski dense in $B$."
- **Note**: For $m \ge 2$, the condition that $w$ is not a group law (even of $T_m(K)^\times$) is not sufficient. For every algebraically closed field $K$, the commutator word $w = x_0 x_1 x_0^{-1} x_1^{-1} \in F_2$ is not a group law of $T_2(K)^\times$, yet the diagonal projection $T_m(K)^\times \to (K^\times)^m$ is a group homomorphism into an abelian group, so every matrix in $w(T_m(K)^\times)$ has all diagonal entries equal to $1$. Consequently $w(T_m(K)^\times)$ is contained in a proper Zariski-closed subset and fails to be Zariski dense.
- **Counterexample**: `Papers.arxiv_2206_08827.not_dense_wordImage_commutator_upperTriangularGroup` (`Papers/arxiv_2206_08827/ZariskiDensity.lean`) proves over every algebraically closed field $K$ that $w = [x_0, x_1]$ is nontrivial on $T_2(K)^\times$ while $w(T_2(K)^\times)$ is not Zariski dense in $T_2(K)^\times$.
- **Formalization**: Requiring that $w$ is not a group law of $K^\times$ (equivalently $w \notin [F_n, F_n]$, i.e., $\exists v : \mathrm{Fin}\,n \to K^\times,\; w(v) \neq 1$, equivalently some variable has nonzero exponent sum in $w$) repairs the theorem and is both sufficient and necessary for $m \ge 1$ (`dense_wordImage_upperTriangularGroup`, `dense_wordImage_upperTriangularGroup_iff`, `dense_wordImage_borelSubgroup`, `dense_wordImage_borelSubgroup_iff`).

### 2. Displayed $3 \times 3$ witness matrices for $(x_1 x_2 - x_2 x_1)^2$ (Example 2.2 / Example 2.4, `sec_prelim.tex`, lines 35–51)

- **Compiled claim**: In Example 2.2 (motivating Definition 2.3 and Example 2.4), the specific pair of matrices
  $$u_1 = \begin{pmatrix} 1 & 2 & 0 \\ 0 & 1 & 3 \\ 0 & 0 & 1 \end{pmatrix}, \qquad u_2 = \begin{pmatrix} 1 & 4 & 0 \\ 0 & 2 & 5 \\ 0 & 0 & 1 \end{pmatrix}$$
  is asserted to satisfy $(u_1 u_2 - u_2 u_1)^2 \neq 0$ over a general field $K$.
- **Note**: A direct computation gives $(u_1 u_2 - u_2 u_1)^2 = -6 E_{1, 3}$, which vanishes whenever $\mathrm{char}(K) \in \{2, 3\}$.
- **Counterexample**: `Papers.arxiv_2206_08827.displayed_commutatorSq_eval_eq_neg_six` and `displayed_commutatorSq_eval_zero_zmod_two_three` (`Papers/arxiv_2206_08827/Prelim.lean`).
- **Formalization**: The claim in Example 2.4 that $(x_1 x_2 - x_2 x_1)^2$ has order $2$ holds over every field $K$, witnessed by $u_1 = E_{0, 1} + E_{1, 2}$ and $u_2 = E_{1, 1}$, which yield $(u_1 u_2 - u_2 u_1)^2 = -E_{0, 2} \neq 0$ (`not_satisfiesPoly_commutatorSqPoly_upperTriangular_three`, `hasPolyOrder_commutatorSqPoly`).

### 3. Spillover in the residue-matrix construction for Proposition 5.16 (`sec_waring.tex`, lines 496–537 and 639–680)

- **Compiled proof step**: In the proof of Proposition 5.16 (and the preceding $m = 7, t = 3$ Example 5.15), the target matrix $X \in T_m(K)^{(t - 1)}$ is decomposed by row residues mod $t$ as $X = X_1 + \cdots + X_d$, and the proof constructs a single tuple $u^{(a)}$ for each residue class $a$ claiming $p(u^{(a)}) = X_a$ (so rows $b \not\equiv a \pmod{t}$ of $p(u^{(a)})$ vanish).
- **Note**: When a cyclic shift of the chosen nonzero multi-index polynomial $p_{i_1 \cdots i_t}$ is also nonzero (for instance $p = [x_0, x_1][x_1, x_2][x_2, x_0]$ at $m = 7, t = 3$, which has order $3$ and $I_p = 2$), the entries placed in $u^{(1)}$ to realize row $1$ (0-indexed row $0$) necessarily spill over into row $2$ (0-indexed row $1$): whenever $(p(u^{(1)}))_{0, 3} \neq 0$, the entry $(p(u^{(1)}))_{1, 4}$ is also nonzero, contradicting $p(u^{(1)}) = X_1$.
- **Counterexample**: `Papers.arxiv_2206_08827.waring_proof_step_spillover_counterexample` (`Papers/arxiv_2206_08827/WaringCounterexamples.lean`).
- **Formalization**: Proposition 5.16 itself holds unconditionally (even without assuming $I_p \ge 2$ or splitting matrices into nonzero-entry summands). Solving all $d = \min\{t, m - t\}$ residue-class tuples simultaneously by lexicographic `(gap, row)` recursion absorbs all spillover from earlier entries into the later corrections, yielding $\sum^d p(T_m(K)) = T_m(K)^{(t - 1)}$ over every infinite field $K$ (`kFoldSum_polyImage_eq_upperTriangularFilter` in `Papers/arxiv_2206_08827/Waring.lean`).

### 4. Unswapped matrix ansatz in Case 3 of Proposition 5.17 (`sec_waring.tex`, lines 688–710)

- **Compiled proof step**: In the third subcase of Proposition 5.17 ($p_{i_0 j_0} \neq 0$ and $p_{j_0 i_0} = p_{i_0 i_0} = p_{j_0 j_0} = 0$), the proof sets all strictly upper-triangular entries of $u_{j_0}$ to $1$, sets $(u_{i_0})_{1, 2} = 1$, and solves the remaining strictly upper-triangular entries of $u_{i_0}$ to realize $p(u) = X$.
- **Note**: Because $p_{j_0 i_0} = p_{i_0 i_0} = p_{j_0 j_0} = 0$, the $(1, 3)$ (0-indexed $(0, 2)$) entry of $p(u)$ equals $p_{i_0 j_0}(\vec{a}_{0, 1, 2}) (u_{i_0})_{0, 1} (u_{j_0})_{1, 2} = p_{i_0 j_0}(\vec{a}_{0, 1, 2})$, which is completely independent of the solved entries $(u_{i_0})_{1, 2}$ and $(u_{i_0})_{0, 2}$ and therefore cannot match an arbitrary $x_{1, 3}$.
- **Counterexample**: `Papers.arxiv_2206_08827.waring_order_two_case3_counterexample` (`Papers/arxiv_2206_08827/WaringCounterexamples.lean`) exhibits $p = [x_0, x_2][x_1, x_3]$ on $T_3(K)$.
- **Formalization**: Swapping the roles of $u_{i_0}$ and $u_{j_0}$ — setting the first superdiagonal of $u_{i_0}$ to $1$ (with all higher superdiagonals $0$) and recursively solving the strictly upper-triangular entries of $u_{j_0}$ along increasing superdiagonal distance — gives direct single-evaluation surjectivity $p(T_m(K)) = T_m(K)^{(1)}$ (`polyImage_eq_filter_one_of_order_two_asymmetric` in `Papers/arxiv_2206_08827/Waring.lean`), and the full order-$2$ Proposition 5.17 $p(T_m(K)) + p(T_m(K)) = T_m(K)^{(1)}$ holds over every infinite field $K$ (`waring_two_of_hasPolyOrder_two`).

## Source & Attribution

- **Title**: *The image of polynomials and Waring type problems on upper triangular matrix algebras*
- **Author(s)**: Saikat Panja, Sachchidanand Prasad
- **Copyright**: Copyright © 2023 Saikat Panja, Sachchidanand Prasad (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2206.08827 (`arXiv:2206.08827v4`); DOI: https://doi.org/10.1016/j.jalgebra.2023.04.027; Journal of Algebra
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every theorem, proposition, lemma, and example in the paper — together with Drensky's theorem (Theorem 2.5) on the $T$-ideal of $T_m(K)$ and verified counterexamples and repairs for the discrepancies recorded in `## Formalization Notes` — is formalized and proved completely with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All paper-specific declarations live inside `namespace Papers.arxiv_2206_08827`.

Open conjectures discussed in the paper (the L'vov–Kaplansky conjecture, the Fagundes–de Mello conjecture, and the upper-triangular Waring-two conjecture) are defined as reusable `Prop` statements in `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Conjectures` without being assumed as axioms.

## Module Map

### Paper Modules (`Papers/arxiv_2206_08827/`)

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2206_08827.lean` | Pure barrel module re-exporting all paper modules. |
| `Papers/arxiv_2206_08827/Prelim.lean` | `UpperTriangularAlg`, `polyImage`, `HasZeroConstTerm`, `HasPolyOrder`, `commutatorSqPoly` (Example 2.4), `T_4(K)^{(2)}` example, scalar surjectivity, and multivariate polynomial nonvanishing lemmas (Lemma 3.3, Proposition 4.8). |
| `Papers/arxiv_2206_08827/MultiIndex.lean` | Strictly increasing index chains (`strictChains`), multi-index $p$-inductive polynomials (`wordMipPoly`, `mipPoly`), generalized matrix product and polynomial entry formulas (Proposition 4.2, Proposition 4.4), and corner extraction. |
| `Papers/arxiv_2206_08827/MultiIndexFour.lean` | Explicit $4 \times 4$ product and polynomial-map formulas (Lemma 3.1, Lemma 3.2) and the worked examples $x^2 + y + z$ and $xy + yx$. |
| `Papers/arxiv_2206_08827/CaseFour.lean` | Complete order-based classification of $p(T_4(K))$ (Theorem 3.4) and $p(T_3(K))$ (`image_upperTriangular_four_of_hasPolyOrder`, `image_upperTriangular_three_of_hasPolyOrder`). |
| `Papers/arxiv_2206_08827/ZariskiDensity.lean` | Upper-triangular conjugation diagonalization (Lemma 5.1), diagonal inclusion (Lemma 5.2), Zariski density of order-$0$ polynomial images (Proposition 5.3), and Zariski density of word-map images on $T_m(K)^\times$ and Borel subgroups of $GL_m(K)$ (Theorem 6.1, including the commutator counterexample and sharp characterization). |
| `Papers/arxiv_2206_08827/MainImage.lean` | General-$m$ image characterizations for order $\ge m$, order $m - 1$ (Proposition 5.4), order $1$ (Proposition 5.5), filtration containment (Proposition 5.6), and strict containment in $T_5(K)$ (Example 5.7). |
| `Papers/arxiv_2206_08827/WaringDefs.lean` | Sumsets `kFoldSum`, minimum distinct index count `minDistinctIndexCount` ($I_p$), and chain-rank combinatorics (`etaStar`). |
| `Papers/arxiv_2206_08827/WaringCyclic.lean` | Cyclic-shift Waring-$2$ engine proving $p(T_m(K)) + p(T_m(K)) = T_m(K)^{(t-1)}$ for $I_p = 1$ (Proposition 5.11) and cyclic nonvanishing (Proposition 5.14). |
| `Papers/arxiv_2206_08827/WaringCounterexamples.lean` | Verified counterexamples to the intermediate residue-spillover claim and the unswapped order-$2$ Case 3 matrix ansatz (see `## Formalization Notes`). |
| `Papers/arxiv_2206_08827/Waring.lean` | Simultaneous residue-class recursion proving the general Waring bound $d = \min\{t, m - t\}$ (Proposition 5.16), the order-$2$ Waring proposition (Proposition 5.17), and direct single-evaluation surjectivity in the asymmetric order-$2$ case. |
| `Papers/arxiv_2206_08827/MainTheorem.lean` | Main five-part classification theorem `main_theorem_upperTriangular_polyImage` (Theorem 5.18). |

### Supporting Library Modules (`PaperLib/`)

| Module | Contents |
|:--- |:--- |
| `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Basic` | Filtration ideals `Matrix.upperTriangularFilter`, matrix-unit basis and `finrank`, chain embeddings, and commutator ideal powers. |
| `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Koszul` | Degree-$2$ Koszul exactness for finitely supported polynomials over additive abelian groups (`Finsupp.koszul_exact_deg_two`). |
| `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Drensky` | Complete proof of Drensky's theorem characterizing the $T$-ideal of $T_m(K)$ over infinite fields (`Algebra.tIdeal_upperTriangular_eq_commutatorPow`, `Algebra.tIdeal_upperTriangular_nat_eq_tIdealSpan`). |
| `PaperLib.Algebra.PolynomialIdentity.UpperTriangular.Conjectures` | Canonical `Prop` formulations of `Algebra.LvovKaplanskyConjecture` (plus the $1 \times 1$ base case), `Algebra.FagundesDeMelloConjecture`, and `Algebra.UpperTriangularWaringTwoConjecture`. |

## Verification

Build and check the complete formalization with:

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2206_08827
```
