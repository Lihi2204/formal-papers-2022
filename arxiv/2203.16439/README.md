# Self-dual Hadamard bent sequences (`arXiv:2203.16439v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern compiled text in `main.tex`
(`arXiv:2203.16439v2`).

### 1. Section 2.4, Lemma 1 (lines 183–185): Column vs. Row Code and Covering Radius

- **Source statement**: For an even perfect square $v$ and Hadamard matrix $H$ of order $v$ with
  code $C$ built from the columns of $H$ and their opposites, the paper states that $X \in \{\pm
  1\}^v$ is a bent sequence attached to $H$ (i.e., $H X / \sqrt{v} \in \{\pm 1\}^v$) if and only
  if $\min_{Y \in C} d(X, Y) = r(C) = (v - \sqrt{v}) / 2$.
- **Note**: Because $C$ is formed from the *columns* of $H$, the distance $\min_{Y \in C}
  d(X, Y)$ is governed by $(H^\top X)_j$, so attaining $(v - \sqrt{v}) / 2$ characterizes bentness
  for $H^\top$, not for $H$ when $H$ is non-symmetric. Moreover, the covering-radius equality $r(C)
  = (v - \sqrt{v}) / 2$ holds if and only if $H^\top$ admits at least one bent sequence, which is
  needed to equate $\min_{Y \in C} d(X, Y) = r(C)$ with $\min_{Y \in C} d(X, Y) = (v -
  \sqrt{v}) / 2$.
- **Counterexample**: At $v = 4$ ($u = 1$), `Matrix.hadamardFourDiagFlip` (obtained from the
  regular $4 \times 4$ matrix by negating row $0$) is a real Hadamard matrix whose column code has
  covering radius $(4 - 2) / 2 = 1$ (since $H^\top$ admits $(-1, 1, 1, 1)$ as a bent sequence), yet
  the all-ones vector is bent for $H$, fails bentness for $H^\top$, and lies at Hamming distance
  $0 \ne 1$ from the column code (`hadamardFourDiagFlip_colCode_witness`,
  `lemmaOne_literal_colCode_disproof`, `lemmaOne_literal_colCode_coveringRadius_disproof` in
  `Defs.lean`).
- **Formalization**: Proved as `lemmaOne_colCode_repaired` and `lemmaOne_colCode_repaired_coveringRadius`
  (relating `Matrix.hadamardColCode H` to bent sequences of `Hᵀ`), alongside the row-code variants
  `lemmaOne_rowCode_repaired` and `lemmaOne_rowCode_repaired_coveringRadius` (relating
  `Matrix.hadamardRowCode H` to bent sequences of `H`), plus `lemmaOne_coveringRadius_colCode_iff`
  and `lemmaOne_coveringRadius_rowCode_iff` (`Defs.lean`).

### 2. Section 3.1, Theorem 1 (lines 233–234): Missing Inverse/Transpose on the Second Factor

- **Source statement**: Under the action $(P, Q) \cdot H = P H Q$ of $G(v)$ (lines 210–212),
  Theorem 1 states that $(T_{A, b, d, c}, T_{(A^{-1})^\top, d, b, c(-1)^{\langle b, d \rangle}})
  \in \mathrm{Aut}(S_v)$.
- **Note**: The proof establishes the intertwining identity $S_v T_{A, b, d, c} =
  T_{(A^{-1})^\top, d, b, c(-1)^{\langle b, d \rangle}} S_v$, which rearranges to
  $T_{A, b, d, c} S_v Q^{-1} = S_v$ (or $T_{A, b, d, c} S_v Q^\top = S_v$ since $Q$ is orthogonal),
  so the second component in $\mathrm{Aut}(S_v)$ is $Q^{-1} = Q^\top$ rather than $Q$.
- **Counterexample**: At $m = 2$ ($v = 4$), taking $A = I_2$, $b = d = (1, 0)$, and $c = 1$ gives
  $Q = T_{I_2, b, b, -1}$ with $Q^2 = -I_4$, so $P S_4 Q = -S_4 \ne S_4$ (`thmOne_literal_witness`
  and `thmOne_literal_disproof` in `SylvesterAut.lean`).
- **Formalization**: Formalized the exact intertwining equations (`sylvesterZMod2_mul_extAffineMatrix`,
  `extAffineMatrix_mul_sylvesterZMod2`) and the repaired membership theorem `thmOne_repaired_aut`
  for $(P, \mathrm{op}\,Q^{-1}) \in \mathrm{hadamardAut}\,(S_{2^m})$ (`SylvesterAut.lean`).

### 3. Section 3.1, Remark 1 (lines 290–305): Orders of $\mathcal{O}_m$ at Odd $m = 3, 5, 7$

- **Source statement**: Following Janusz's formulas for $|\mathcal{O}_m|$, the Remark lists the
  values $1, 2, 8, 48, 768, 23040, 1474560, 185794560$ for small $m$, and states that the number of
  extended affine transforms in $\mathrm{SAut}(S_{2^m})$ is $|\mathcal{O}_m| 2^m$.
- **Note**: Evaluating Janusz's odd-dimension formula $|\mathcal{O}_{2k+1}| = 2^{k^2}
  \prod_{i=1}^k (2^{2i} - 1)$ at $m = 3, 5, 7$ ($k = 1, 2, 3$) yields $6, 720, 1451520$ rather than
  $8, 768, 1474560$ (the latter appear to come from using $2^{2k}$ in place of $2^{2k} - 1$ for the
  last factor). In addition, the count $|\mathcal{O}_m| 2^m$ of transforms in $\mathrm{SAut}(S_{2^m})$
  requires $m \ge 1$: at $m = 0$, $b = 0$ has even Hamming weight while $c \in \{1, -1\}$ still
  varies, giving $2$ transforms rather than $|\mathcal{O}_0| 2^0 = 1$.
- **Verification**: Exact evaluations `orthogonalGroup_zmodTwo_small_cards`, inequality proofs
  `orthogonalGroup_zmodTwo_three_ne_eight`, `orthogonalGroup_zmodTwo_five_ne_768`,
  `orthogonalGroup_zmodTwo_seven_ne_1474560`, `remark_small_odd_errata_disproof`, and the $m \ge 1$
  count `card_extAffineSAutSet` together with `card_extAffineSAutSet_zero_ne` (`SylvesterAut.lean`).

### 4. Section 3.3.3 (lines 451, 468, 471): Group Closure of $C_2(H)$, Dualities, and Polarities

- **Source statement**: Subsection 3.3.3 defines $C_2(H) = \{P \in C(H) \mid P^2 = I\}$ as a
  "group", states that the set of all dualities of $(\mathcal{V}, \mathcal{B}, \mathcal{I})$ forms
  "a group for map composition", and concludes in Theorem 4 that for symmetric $H$, "the group
  $C_2(H)$ coincides with the group of polarities of the above incidence structure".
- **Note**: Elements of order dividing $2$ in a non-abelian group need not be closed under
  multiplication, and a duality swaps points and blocks so the composition of two dualities maps
  points to points (an automorphism/collineation) rather than swapping points and blocks again;
  similarly, the product of two polarities need not be an involution.
- **Counterexamples**:
  1. For the symmetric regular Hadamard matrix `Matrix.hadamardFourRegular`, two transpositions
     $(0\;1)$ and $(1\;2)$ lie in `hadamardPermInvolutionSet` (and hence in
     `hadamardMatrixPolaritySet`), while their product $(0\;1\;2)$ has order $3 \ne 1, 2$
     (`c2_not_mul_closed_hadamardFourRegular`, `matrixPolaritySet_not_mul_closed_hadamardFourRegular`
     in `DigraphAut.lean`).
  2. For the non-symmetric regular Hadamard matrix $H = H_4 \cdot P_{(1\;2\;3)}$ (which admits
     $(1, 1, 1, 1)$ as a self-dual bent sequence), the transposition matrix $P = P_{(2\;3)}$ is a
     duality ($P A P^\top = A^\top$), yet $P^2 = I_4$ is not a duality ($A \ne A^\top$)
     (`duality_not_mul_closed_nonsymm_hadamard` in `DigraphAut.lean`).
- **Formalization**: Formalized `hadamardPermInvolutionSet H` and `hadamardMatrixPolaritySet H` as sets
  rather than subgroups, bridged to `Configuration.IsPolarity` via
  `permMatSubgroupEquiv_mem_polaritySet_iff_isPolarity`, and proved the set equality
  `thmFour_c2_eq_matrixPolaritySet` for symmetric Hadamard matrices `H` (`DigraphAut.lean`).

## Source & Attribution

- **Title**: *Self-dual Hadamard bent sequences*
- **Author(s)**: Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov, Patrick Solé
- **Copyright**: Copyright © 2022 Minjia Shi, Yaya Li, Wei Cheng, Dean Crnković, Denis Krotov,
  Patrick Solé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.16439 (`arXiv:2203.16439v2`); DOI:
  https://doi.org/10.1007/s11424-023-2276-8; J. Syst. Sci. Complex. 36(2) 2023, 894–908
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint. No endorsement by or affiliation with the original authors or copyright holders
  is implied.

## Scope & Verification

All definitions, lemmas, propositions, theorems, corollaries, constructions, and remarks with
mathematical proofs in `arXiv:2203.16439v2` are formalized inside `namespace Papers.arxiv_2203_16439`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with reusable
Hadamard-matrix, bent-sequence, Crnković regular Hadamard, and binary orthogonal-group theory in
`PaperLib`. Conjecture 1 (`Matrix.SelfDualBentConjecture`) and Kharaghani's conjecture
(`Matrix.KharaghaniBushConjecture`) are represented as explicit `Prop` predicates, and
`conjectureOne_of_kharaghani` proves `KharaghaniBushConjecture → SelfDualBentConjecture`.

Out of scope (purely empirical Magma/GitHub database counts and hardware PUF application prose):
the Magma Hadamard database tables in Section 3.3.2 (lines 427–448), Section 5 (Tables 1–2,
lines 580–650), Section 6 PUF discussion (lines 652–665), and external database construction prose
in Appendix A (lines 679–706), except the group-order formula `(v! 2^v)^2 = 147456` at `v = 4`
(Section 7, line 677), which is formalized as `card_hadamardGroup` and `card_hadamardGroup_fin_four`.

Four statement discrepancies in `arXiv:2203.16439v2` are documented with compiling counterexamples
and proved repairs in `## Formalization Notes`.

## Conditional Hypotheses

Conjecture 1 (`Matrix.SelfDualBentConjecture`, `main.tex:359`) and Kharaghani's conjecture
(`Matrix.KharaghaniBushConjecture`, Kharaghani 2000, `main.tex:130, 357`) are formalized as
explicit `Prop` predicates in `PaperLib.Combinatorics.HadamardMatrix.BentSequence` (never as
kernel axioms). In `Papers/arxiv_2203_16439/RegularBent.lean`, `conjectureOne_of_kharaghani` and
`conjectureOne_even_isSquare_of_kharaghani` prove `Matrix.KharaghaniBushConjecture →
Matrix.SelfDualBentConjecture` under standard Lean axioms.

## Module Map

### `PaperLib` Foundations
- [`PaperLib/Combinatorics/HadamardMatrix/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HadamardMatrix/Basic.lean):
  Real, normalized, regular, and Bush-type Hadamard matrices, Sylvester `S_{2^h}` bridge, and
  concrete regular witnesses of orders `4` and `16`.
- [`PaperLib/Combinatorics/HadamardMatrix/BentSequence.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HadamardMatrix/BentSequence.lean):
  Sign vectors, bent and self-dual bent sequences, Hadamard row/column codes and covering radius,
  `Matrix.KharaghaniBushConjecture`, `Matrix.SelfDualBentConjecture`, and concrete witnesses.
- [`PaperLib/Combinatorics/HadamardMatrix/CrnkovicRegular.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/HadamardMatrix/CrnkovicRegular.lean):
  Crnković's (2006) explicit regular Hadamard construction of order `4p^2` and line sum `2p`.
- [`PaperLib/LinearAlgebra/Matrix/OrthogonalF2.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/LinearAlgebra/Matrix/OrthogonalF2.lean):
  Janusz's cardinality theorem for `Matrix.orthogonalGroup (Fin m) (ZMod 2)` and small-`m` values.

### Paper Formalization (`Papers/arxiv-2203.16439`)
- [`Defs.lean`](Papers/arxiv_2203_16439/Defs.lean): Section 2 sets `bentSeqSet`/`S(H)`, duality, Sylvester specialization,
  order conditions, and Section 2.4 Lemma 1 disproof and column/row covering-radius repairs.
- [`MonomialAut.lean`](Papers/arxiv_2203_16439/MonomialAut.lean): Monomial group `M(v)`, Hadamard group `G(v)`, `Aut(H)`,
  `SAut(H)`, `C(H)` with exact divisibility `|C(H)| ∣ |SAut(H)| ∣ |Aut(H)|`, strong equivalence,
  Propositions 1–3, and `|G(4)| = 147456`.
- [`SylvesterAut.lean`](Papers/arxiv_2203_16439/SylvesterAut.lean): Extended affine transforms `T_{A,b,d,c}`, intertwining
  identity, Theorem 1 (disproof and repair), Corollary 1, `|O_m(F_2)| * 2^m` (`m ≥ 1`), and
  small-`m` Remark 1 discrepancy refutations.
- [`RegularBent.lean`](Papers/arxiv_2203_16439/RegularBent.lean): Proposition 4, Corollary 2 (`4p^2`, including `36` and
  `196`), Proposition 5 (Bush-type lower bound `2^(2u)`), Conjecture 1, and Proposition 6
  (Kronecker products, including `4, 16, 36, 64, 144, 196`).
- [`DigraphAut.lean`](Papers/arxiv_2203_16439/DigraphAut.lean): Digraph adjacency matrices, strong automorphism digraph
  `G(H)` and Theorem 2, permutation digraph `Γ(H)` and Theorem 3, `C₂(H)`, `Configuration.IsPolarity`
  bridge, Subsection 3.3.3 group-closure counterexamples, and Theorem 4.
- [`SearchMethods.lean`](Papers/arxiv_2203_16439/SearchMethods.lean): Section 4 exhaustion, linear algebra search, Remark 5
  zero-column obstruction, greedy invertible submatrix algorithm, and Gröbner-basis ideal equivalence
  with the worked `v = 4` rational system.

## Verification Commands

```bash
lake build Papers.arxiv_2203_16439.Defs Papers.arxiv_2203_16439.MonomialAut \
  Papers.arxiv_2203_16439.SylvesterAut Papers.arxiv_2203_16439.RegularBent \
  Papers.arxiv_2203_16439.DigraphAut Papers.arxiv_2203_16439.SearchMethods
lake exe runLinter --no-build Papers.arxiv_2203_16439.Defs Papers.arxiv_2203_16439.MonomialAut \
  Papers.arxiv_2203_16439.SylvesterAut Papers.arxiv_2203_16439.RegularBent \
  Papers.arxiv_2203_16439.DigraphAut Papers.arxiv_2203_16439.SearchMethods
lake exe module-system Papers.arxiv_2203_16439.Defs Papers.arxiv_2203_16439.MonomialAut \
  Papers.arxiv_2203_16439.SylvesterAut Papers.arxiv_2203_16439.RegularBent \
  Papers.arxiv_2203_16439.DigraphAut Papers.arxiv_2203_16439.SearchMethods
lake exe axioms --module Papers.arxiv_2203_16439.Defs \
  --module Papers.arxiv_2203_16439.MonomialAut \
  --module Papers.arxiv_2203_16439.SylvesterAut \
  --module Papers.arxiv_2203_16439.RegularBent \
  --module Papers.arxiv_2203_16439.DigraphAut \
  --module Papers.arxiv_2203_16439.SearchMethods
```
