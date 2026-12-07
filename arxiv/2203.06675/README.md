# Clumsy Packing of Polyominoes in Finite Space (`arXiv:2203.06675`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All main theorem, lemma, and corollary statements in Section 3 of *Clumsy Packing of Polyominoes in Finite Space* (`PolyPaperMarch2022.tex`, `arXiv:2203.06675`, submitted 2022-03-13) are mathematically true and proved unconditionally in Lean with standard Lean axioms. Below are two proof-step discrepancies in Section 3.3, one boundary qualification in the proof of the general free $L$-polyomino upper bound, and a counterexample to the conjectured bound in Section 4.2.

### 1. Final anchor row in the proof of Theorem `\label{thm:fixed T polyomino b leq 2a}`

- **Source location**: `PolyPaperMarch2022.tex`, line 482 (`arXiv:2203.06675`).
- **Note**: In the upper-bound construction for $T_{a,b}$ with $b \le 2a$ on the $n \times n$ board ($n = 2a + b + 1$), the proof places anchors at $C_{\lfloor b/2 \rfloor + a + 1, y}$ with $y \equiv b + 1 \pmod{2b + 1}$ and, when $n \bmod (2b + 1) \ge b + 1$, adds a final copy at anchor $C_{\lfloor b/2 \rfloor + a + 1, n - (b + 1)}$. Whenever $n \equiv b + 1 \pmod{2b + 1}$ (for example $a = 3, b = 1, n = 8$ or $a = 5, b = 2, n = 13$), the preceding copy in the arithmetic progression has anchor row $n - (2b + 1)$ and its vertical stem reaches row $n - (b + 1)$, so the added copy overlaps it at $C_{\lfloor b/2 \rfloor + a + 1, n - (b + 1)}$.
- **Lean witness**: [`tPolyAt_clamp_sub_one_overlap`](Papers/arxiv_2203_06675/TPolyomino.lean) proves that for any $1 \le b \le 2a$ with $(2a + b + 1) \bmod (2b + 1) = b + 1$, both copies fit on the board and are not disjoint.
- **Resolution**: Placing the final clamped copy at row $n - b = 2a + 1$ instead of $n - (b + 1)$ yields a pairwise disjoint maximal fixed packing of size $\lceil (2a + 1)/(2b + 1) \rceil$, proving [`cpFixed_tPoly_le`](Papers/arxiv_2203_06675/TPolyomino.lean).

### 2. Anchor row restriction in the proof of Theorem `\label{thm:free T polyomino a=b}`

- **Source location**: `PolyPaperMarch2022.tex`, line 524 (`arXiv:2203.06675`).
- **Note**: Arguing by contradiction that $cp^{free}(T_{a,a}) = 1$ on the $(3a + 1) \times (3a + 1)$ board with a single unrotated $T_{a,a}$ leaving column $n$ empty, the proof asserts that the anchor must lie in the first $a + 1$ rows and places $TR_{a,a}$ at $C_{n, 2a + 1}$. In fact, valid unrotated anchors can have row index up to $2a + 1$ (since $T_{a,a}$ has height $a + 1$); when the anchor lies in row $2a + 1$ (for instance $a = 1, n = 4$ with $T_{1,1}$ at $C_{2,3}$), $TR_{1,1}$ placed at $C_{4,3}$ overlaps $T_{1,1}$ at $C_{3,3}$.
- **Lean witness**: [`tPolyAt_diag_anchor_overlap_tRot1At`](Papers/arxiv_2203_06675/TPolyomino.lean) verifies on the $4 \times 4$ board that `tPolyAt 1 1 2 3` fits with column $4$ empty, `tRot1At 1 1 4 3` fits, and the two intersect at $(3, 3)$.
- **Resolution**: Using the two-case argument from the proof of Theorem `\label{thm:free T polyomino bounds}` (placing $TR^2_{a,a}$ at $C_{x+1, n}$ when $y \le 2a$, and $TR_{a,a}$ at $C_{n, a+1}$ when $y = 2a + 1$) proves [`cpFree_tPoly_diag`](Papers/arxiv_2203_06675/TPolyomino.lean) unconditionally.

### 3. Parameter range for the five-piece construction in Theorem `\label{thm:free L polyominoes}`

- **Source location**: `PolyPaperMarch2022.tex`, line 410 (`arXiv:2203.06675`).
- **Note**: The proof constructs a $5$-piece free packing by embedding four rotated copies of $L_{a,b}$ into a $(b + 2) \times (b + 2)$ square and adding $LR^2_{a,b}$ at anchor $C_{a+b+1, b+3}$. When $a = 1$, $b + 3 = n + 1 > n$, so $C_{a+b+1, b+3}$ lies outside the $n \times n$ board; when $a = b$, the four copies inside the $(b + 2) \times (b + 2)$ square overlap (indeed $4(2a + 1) > (a + 2)^2$ for $a \in \{1, 2, 3\}$). The $5$-piece configuration applies to $2 \le a < b$.
- **Resolution**: The theorem statement $2 \le cp^{free}(L_{a,b}) \le 5$ holds for all $1 \le a \le b$ by combining the $a = 1$ bound (`cpFree_lPoly_one_le_four`, using $4$ pieces), the $a = b$ theorem (`cpFree_lPoly_diag`, giving $2$), and the $5$-piece construction for $2 \le a < b$ (`isFreePacking_lPoly_five` and `cpFree_lPoly_bounds` in [`LPolyomino.lean`](Papers/arxiv_2203_06675/LPolyomino.lean)).

### 4. Negative right-hand side in Conjecture `\label{conj:fixed L polyominoes}`

- **Source location**: `PolyPaperMarch2022.tex`, lines 639–641 (`arXiv:2203.06675`).
- **Note**: Section 4.2 states as a conjecture that for a fixed $L$-polyomino $L_{a,b}$ with $b < a$ (noting also that Definition `\label{def:L polyomino}` requires $0 < a \le b$),
  $$cp^{fix}(L_{a,b}) \le \left\lfloor \frac{n}{(a+2)^2 + a} \right\rfloor (a+1) + \left\lceil \frac{n - \left\lceil \frac{n}{(a+1)^2 + a} \right\rceil (a+1)^2 - a}{a+1} \right\rceil.$$
  For $a = 2, b = 1$ ($n = 4$), the right-hand side evaluates to $0 + \lceil (4 - 1 \cdot 9 - 2)/3 \rceil = -2$, whereas $cp^{fix}(L_{2,1}) \ge 1$ (in fact $cp^{fix}(L_{2,1}) = 2$).
- **Lean witness**: [`not_fixedLConjectureProp`](Papers/arxiv_2203_06675/LPolyomino.lean) provides a formal counterexample to `fixedLConjectureProp` at $a = 2, b = 1$.

## Source & Attribution

- **Title**: *Clumsy Packing of Polyominoes in Finite Space*
- **Author(s)**: Emma Miller, Mitchel O'Connor, Nathan Shank
- **Copyright**: Copyright © 2022 Emma Miller, Mitchel O'Connor, Nathan Shank (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06675 (`arXiv:2203.06675v1`, submitted 2022-03-13); arXiv math.CO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, lemmas, theorems, corollaries, and explicit packing examples in Sections 2 and 3 of `PolyPaperMarch2022.tex` (`arXiv:2203.06675`), together with the verified rectangular bounds from Section 4.1 (`cpFree (rectPoly 3 6) ≤ 8` and `cpFree (rectPoly 3 9) ≤ 9` with empty $7 \times 8$ corners) and the formal statement and refutation of the Section 4.2 fixed-$L$ upper-bound conjecture. Open questions (`Question` 4.1–4.5) are not formalized as propositions since they pose open problems rather than assertions.

All results are proved unconditionally in Lean with standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) using genuine lattice-cell configurations `Finset (ℤ × ℤ)` on `Combinatorics.Grid.gridGraphZ2` and `Combinatorics.Chessboard.squareBoard`.

## Section-to-Module Mapping

| Source Section | Lean Module | Main Results |
|:--- |:--- |:--- |
| Section 2 (*Background and Definitions*) | [`Basic.lean`](Papers/arxiv_2203_06675/Basic.lean) | `squareBoardFinset`, `shiftPolyomino`, `rotatePolyomino`, `boardRotate90Poly`, `FixedEquiv`, `FreeEquiv`, `IsValidArrangement`, `IsFixedPacking`, `IsFreePacking`, `cpFixed`, `cpFree`, `exists_isClumsyFixedPacking`, `exists_isClumsyFreePacking`, `exists_unrotated_freePacking_of_mem` |
| Section 3.1 & 4.1 (*Rectangular Polyominoes*) | [`Rectangular.lean`](Papers/arxiv_2203_06675/Rectangular.lean) | `rectPoly`, `straightVert`, `straightHoriz`, `cpFixed_rectPoly_one_one`, `cpFree_rectPoly_one_one`, `straight_polyominoes_cp`, `cpFixed_rectPoly`, `cpFree_rectPoly_three_six_le`, `cpFree_rectPoly_three_nine_le` |
| Section 3.2 & 4.2 (*$L$ Polyominoes*) | [`LPolyomino.lean`](Papers/arxiv_2203_06675/LPolyomino.lean) | `lPoly`, `lRot1`–`lRot3`, `cpFixed_lPoly_diag`, `div_three_le_cpFixed_lPoly_one`, `two_le_cpFree_lPoly`, `cpFree_lPoly_diag`, `cpFree_lPoly_bounds`, `cpFree_lPoly_one_bounds`, `l36FreePacking`, `l27FreePacking`, `fixedLConjectureProp`, `not_fixedLConjectureProp` |
| Section 3.3 (*$T$ Polyominoes*) | [`TPolyomino.lean`](Papers/arxiv_2203_06675/TPolyomino.lean) | `tPoly`, `tRot1`–`tRot3`, `cpFixed_tPoly_le`, `cpFixed_tPoly_gt`, `cpFree_tPoly_diag`, `cpFree_tPoly_bounds`, `t43FreePackingSet`, `cpFree_tPoly_four_three_le` |
| Section 3.4 (*Plus Polyominoes*) | [`PlusPolyomino.lean`](Papers/arxiv_2203_06675/PlusPolyomino.lean) | `plusPoly`, `plusPolyAt`, `cpFree_plusPoly_eq_cpFixed`, `cpFixed_plusPoly`, `cpFree_plusPoly` |
| Umbrella | [`../arxiv-2203.06675.lean`](Papers/arxiv_2203_06675/) | Public re-export of all paper modules |
| Formalization Notes | `## Formalization Notes` | Statement and proof-step notes |
