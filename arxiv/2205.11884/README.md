# Formalization of `arXiv:2205.11884v1` — *Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

# Source Statement Notes for `arXiv:2205.11884v1`

This file records two coordinate-domain and index-shift discrepancies observed while formalizing
Ryohei Miyadera, Hikaru Manabe, and Shunsuke Nakamura, *Previous Player's Positions of Impartial
Three-Dimensional Chocolate-Bar Games*, `arXiv:2205.11884v1`
(`mainthai.tex`).

---

## Source & Attribution

- **Title**: Previous Player's Positions of Impartial Three-Dimensional Chocolate-Bar Games
- **Authors**: Ryohei Miyadera, Hikaru Manabe, Shunsuke Nakamura
- **Copyright**: Copyright © 2022 Ryohei Miyadera, Hikaru Manabe, Shunsuke Nakamura (retained under the Creative Commons Attribution 4.0 International license)
- **Source**: https://arxiv.org/abs/2205.11884 (`arXiv:2205.11884v1`, submitted May 24, 2022; staged LaTeX source `mainthai.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/; full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode), the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2205_11884.lean` and `Papers/arxiv_2205_11884/*.lean`) together with `README.md` constitute an AI-generated formalization in Lean 4 adapted from `arXiv:2205.11884v1`. Mathematical definitions, examples, lemmas, theorems, and conjectures have been translated into formal Lean 4 declarations and proofs, with coordinate-domain and index-shift notes documented in `## Formalization Notes`. No endorsement by, or affiliation with, the original authors or copyright holders is implied.

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Digraph.ManabeEvenSlopeConjecture` and `Digraph.ChocolateBarModFourOneConjecture` (`PaperLib.Combinatorics.ImpartialGame.ChocolateBar`) are passed as explicit `Prop` hypotheses in `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_isPPosition_iff`, `Papers.arxiv_2205_11884.manabeEvenSlopeConjecture_geom_isPPosition_iff_of_le`, `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_isPPosition_iff`, and `Papers.arxiv_2205_11884.chocolateBarModFourOneConjecture_geom_isPPosition_iff_of_le`; all other declarations in `Papers/arxiv_2205_11884/` are unconditional.

---

## Scope & Module Layout

- **Root umbrella**: `Papers/arxiv_2205_11884.lean` (`Papers.arxiv_2205_11884`)
- **Submodules** (all paper declarations live strictly in `namespace Papers.arxiv_2205_11884`):
  - `Papers/arxiv_2205_11884/Basic.lean`
  - `Papers/arxiv_2205_11884/BitDigits.lean`
  - `Papers/arxiv_2205_11884/ShiftedBitSum.lean`
  - `Papers/arxiv_2205_11884/OddSlopeMoves.lean`
  - `Papers/arxiv_2205_11884/OddSlope.lean`
  - `Papers/arxiv_2205_11884/OtherCases.lean`
- **Mathematical scope**:
  - **Sections 1 and 2 (unconditionally proved)**: All definitions, worked examples, intermediate bit-sum lemmas (Lemmas 1–9), and main results (Theorem 1 and Theorem 2) of `arXiv:2205.11884v1` are formalized and proved unconditionally on both the geometric three-dimensional unit-cube chocolate-bar game (`Digraph.chocolateBarCells` / `Digraph.chocolateBarGeomDigraph`) and the coordinate move digraph (`Digraph.chocolateBarDigraph`).
  - **Section 3 (empirical conjectures, unconditional special cases, and counterexample)**: Section 3 of `arXiv:2205.11884v1` proposes two open conjectures discovered via computer algebra without proofs in the source. Both are formalized via shared `Prop` predicates (`Digraph.ManabeEvenSlopeConjecture` and `Digraph.ChocolateBarModFourOneConjecture` in `PaperLib.Combinatorics.ImpartialGame.ChocolateBar`), never assumed as axioms:
    1. For Conjecture 1, we prove conditional elimination lemmas alongside an **unconditional proof** under standard Lean axioms of the entire `a = 0` (`k = 4m + 2`, `x, z ≤ 2m + 1`) infinite subfamily (`Papers.arxiv_2205_11884.evenSlope_zero_isPPosition_iff`), horizontal bound sharpness at `(1, 1, 2)`, and necessity of the height bound `y ≤ f(x, z)`.
    2. For the second conjecture in Section 3 (`k = 4m + 1`), we prove unconditionally under standard Lean axioms that the literal printed formula `(x + 1) ⊕ y ⊕ (z + 1) = 0` fails at `(4m, 2, 4m + 2)` (where `y = f(4m, 4m + 2) = 2`) for **every** `m ∈ ℕ` (`Papers.arxiv_2205_11884.modFourOne_printed_counterexample`, `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`), formulate the coordinate-shifted conjecture `(x = 0 ∧ y = 0 ∧ z = 0) ∨ (1 ≤ x ∧ 1 ≤ z ∧ (x - 1) ⊕ y ⊕ (z - 1) = 0)` (`Digraph.ChocolateBarModFourOneConjecture`), and prove its `m = 0` (`k = 1`, `f(x, z) = x + z`) case unconditionally for all `x, y, z ∈ ℕ` (`Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff`).

---

## Mathematical Overview

1. **General Impartial Game Grundy Theory & 3D Chocolate-Bar Geometry (`PaperLib.Combinatorics.ImpartialGame.{Grundy,ChocolateBar}`, `Basic.lean`)**:
   - Uses canonical `PaperLib` foundations: computable finite minimum excluded values (`Finset.mex`, `Nat.mex`), Berge's kernel characterization of $\mathcal{P}$-positions (`Digraph.isPPosition_iff_of_invariant`), the Grundy function `Digraph.grundy` on well-founded out-locally-finite game digraphs, the fundamental characterization $\mathcal{G}(\mathbf{p}) = 0 \iff \mathbf{p} \text{ is a }\mathcal{P}\text{-position}$ (Theorem 1, recalled in `Papers.arxiv_2205_11884.grundy_eq_zero_iff_isPPosition`), pre-game realization `Digraph.toPGame`, and Cartesian disjunctive sums `Digraph.cartSum` with Bouton's XOR Grundy theorem (`Digraph.grundy_cartSum`).
   - Models a three-dimensional chocolate bar $CB(f, x, y, z)$ directly as the finite set of unit cubes `Digraph.chocolateBarCells f x y z : Finset (ℕ × ℕ × ℕ)` equipped with axis-aligned groove plane cuts `Digraph.chocolateBarGeomDigraph`, uses the canonical game-digraph isomorphism `Digraph.chocolateBarValidIsoGeom` with the coordinate move digraph `Digraph.chocolateBarDigraph f` on the height cone $\{(x, y, z) \mid y \le f(x, z)\}$, proves the $m \times n$ rectangular and $p \times q \times r$ cuboid Nim Grundy formulas (`(m - 1) ^^^ (n - 1)` and `(p - 1) ^^^ (q - 1) ^^^ (r - 1)`, including the $6 \times 4$ and $5 \times 5 \times 5$ examples from Section 1), and verifies the concrete cuts in Example 2.1.

2. **Binary Nim-Sum & Shifted Partial Bit-Sums $S_t$ (`BitDigits.lean`, `ShiftedBitSum.lean`)**:
   - Formalizes binary digit extraction `Papers.arxiv_2205_11884.bitAt`, uniqueness of base-2 expansions (`bitAt_of_sum_mul_two_pow`), and Definition 1.2's base-2 nim-sum identity (`xor_eq_sum_bitAt_mod_two`) in `BitDigits.lean`.
   - Defines $S_t = \sum_{i = n - t}^n (x_i + z_i - k y_i) 2^i$ (`Papers.arxiv_2205_11884.shiftedBitSum`) for $k = 4m + 3$ and proves Lemmas 1–7 (, , ,  in both low-bit and high-bit forms, , , and ), together with the even-multiple dichotomy splitting $[0, k \cdot 2^{n-t})$ into $[0, 2m \cdot 2^{n-t}] \cup [(2m + 2) \cdot 2^{n-t}, k \cdot 2^{n-t})$ in `ShiftedBitSum.lean`.

3. **Classification of $\mathcal{P}$-Positions for $k = 4m + 3$ (`OddSlopeMoves.lean`, `OddSlope.lean`)**:
   - Proves Lemma 8 (`oddSlope_exists_move_xor_eq_zero`, `oddSlope_exists_xor_eq_zero_cases`, `oddSlope_exists_adj_xor_eq_zero`) in `OddSlopeMoves.lean` by downward bit-by-bit construction of a move from any valid position with $x \oplus y \oplus z \ne 0$ to a valid position with nim-sum $0$.
   - Proves Lemma 9 (`oddSlope_forall_xor_ne_zero_cases`, `oddSlope_forall_adj_xor_ne_zero`) in `OddSlope.lean`, showing that every move from a valid position with $x \oplus y \oplus z = 0$ leaves the nim-sum-zero locus.
   - Combines Lemmas 8 and 9 via `Digraph.isPPosition_iff_of_invariant` to prove Theorem 2 (`oddSlope_isPPosition_iff`, `oddSlope_geom_isPPosition_iff_of_le`) for $y \le \lfloor (x + z) / (4m + 3) \rfloor$, the unconditional geometric characterization `oddSlope_geom_isPPosition_iff` ($x \oplus \min(f(x, z), y) \oplus z = 0$ for all $x, y, z \in \mathbb{N}$), the counterexample `(1, 2, 3)` when $y > f(x, z)$ (`oddSlope_unbounded_height_counterexample`, `not_forall_oddSlope_unbounded_iff`), and concrete 3D benchmarks for $m = 0$ ($k = 3$) and $m = 1$ ($k = 7$) (`oddSlope_intended_domain_examples`).

4. **Even-Slope and $k = 4m + 1$ Families (`OtherCases.lean`)**:
   - Formalizes Section 3's bounded even-slope family $k = 2^{a+2}m + 2^{a+1}$ (`evenSlope`, `evenSlopeBound`), proves the entire $a = 0$ ($k = 4m + 2$, $x, z \le 2m + 1$) case unconditionally (`evenSlope_zero_isPPosition_iff`), proves sharpness of the horizontal bound at $(1, 1, 2)$ (`evenSlope_zero_zero_bound_sharp`), and proves necessity of the height bound (`evenSlope_unbounded_height_counterexample`, `not_forall_evenSlope_unbounded_iff`).
   - Refutes the literal printed formula $(x + 1) \oplus y \oplus (z + 1) = 0$ for $k = 4m + 1$ across all $m \in \mathbb{N}$ via $(4m, 2, 4m + 2)$ (`modFourOne_printed_counterexample`, `not_forall_modFourOne_printed_iff`), and proves the repaired characterization $(x = 0 \wedge y = 0 \wedge z = 0) \vee (1 \le x \wedge 1 \le z \wedge (x - 1) \oplus y \oplus (z - 1) = 0)$ unconditionally for $m = 0$ ($k = 1$) (`modFourOneSlope_zero_isPPosition_iff`, `modFourOneSlope_zero_geom_isPPosition_iff`, `modFourOneSlope_zero_intended_domain_examples`).

---

## Source-to-Lean Correspondence

Paper-local declarations below are in `namespace Papers.arxiv_2205_11884` (abbreviated `P.*` in the table for readability; upstream `PaperLib` declarations carry their full `Digraph.*` / `Finset.*` / `Nat.*` prefix).

| Compiled Source Item (`mainthai.tex`) | Module | Primary Lean Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. 1.1 (, lines 104–107) | `ChocolateBar.lean` | `Digraph.chocolateBarGeomDigraph` |
| Sec. 1, Def. 1.2 (, lines 138–146) | `BitDigits.lean` | `P.bitAt`, `P.sum_bitAt_mul_two_pow`, `P.xor_eq_sum_bitAt_mod_two` |
| Sec. 1, Def. 1.3 (, lines 149–152) | `Remoteness.lean` | `Digraph.IsPPosition`, `Digraph.IsNPosition` |
| Sec. 1, Def. 1.4 (, lines 154–159) | `Grundy.lean` | `Finset.mex`, `Nat.mex`, `Digraph.grundy` |
| Sec. 1, Thm. 1 (, lines 161–164) | `Grundy.lean`, `Basic.lean` | `Digraph.grundy_eq_zero_iff_isPPosition`, `P.grundy_eq_zero_iff_isPPosition`, `P.chocolateBarDigraph_grundy_eq_zero_iff_isPPosition`, `P.chocolateBarGeom_grundy_eq_zero_iff_isPPosition` |
| Sec. 1, Rectangular & cuboid Nim formulas (lines 169–174) | `Basic.lean` | `P.chocolateBarZeroHeightIsoCartSum`, `P.chocolateBar_zero_height_grundy`, `P.rectangularChocolateBar_grundy`, `P.rectangularChocolateBar_six_four_example`, `P.cuboid_grundy_eq_xor`, `P.cuboidChocolateBar_card_and_grundy`, `P.cuboidChocolateBar_five_five_five_example` |
| Sec. 1, Def. 1.5 (, lines 208–210) | `ChocolateBar.lean` | `Digraph.IsMonotoneCeiling`, `Digraph.isMonotoneCeiling_iff_monotone_uncurry` |
| Sec. 1, Def. 1.6 (, lines 212–219) | `ChocolateBar.lean` | `Digraph.chocolateBarCells`, `Digraph.card_filter_chocolateBarCells_column` |
| Sec. 1, Def. 1.7 (, lines 277–283) | `ChocolateBar.lean` | `Digraph.chocolateBarMoveSet`, `Digraph.chocolateBarDigraph`, `Digraph.chocolateBarValidIsoGeom` |
| Sec. 2, Ex. 2.1 (, lines 298–421) | `Basic.lean` | `P.example_cut_14_3_10_to_9_3_10`, `P.example_cut_13_6_7_to_4_3_7` |
| Sec. 2, Eq. (4) (, lines 424–428) | `ShiftedBitSum.lean` | `P.oddSlope`, `P.shiftedBitSum`, `P.shiftedBitSum_self` |
| Sec. 2, Lemma 1 (, lines 432–449) | `ShiftedBitSum.lean` | `P.eq_oddSlope_iff_shiftedBitSum`, `P.oddSlope_lt_iff_shiftedBitSum_lt_zero`, `P.lt_oddSlope_iff_le_shiftedBitSum` |
| Sec. 2, Lemma 2 (, lines 466–476) | `ShiftedBitSum.lean` | `P.exists_even_mul_two_pow_shiftedBitSum`, `P.exists_even_mul_two_pow_shiftedBitSum_of_bitAt` |
| Sec. 2, Lemma 3 (, lines 484–499) | `ShiftedBitSum.lean` | `P.shiftedBitSum_lt_zero_of_lt` |
| Sec. 2, Lemma 4 (, lines 516–531) | `ShiftedBitSum.lean` | `P.shiftedBitSum_nonneg_of_low_bits`, `P.shiftedBitSum_nonneg_of_high_bits` |
| Sec. 2, Lemma 5 (, lines 551–561) | `ShiftedBitSum.lean` | `P.le_shiftedBitSum_of_lt` |
| Sec. 2, Lemma 6 (, lines 575–593) | `ShiftedBitSum.lean` | `P.shiftedBitSum_succ_of_le_two_mul`, `P.shiftedBitSum_succ_lt_zero_of_le_two_mul`, `P.shiftedBitSum_succ_bounds_of_le_two_mul` |
| Sec. 2, Lemma 7 (, lines 625–647) | `ShiftedBitSum.lean` | `P.shiftedBitSum_succ_of_two_mul_add_two_le`, `P.shiftedBitSum_succ_bounds_of_two_mul_add_two_le`, `P.le_shiftedBitSum_succ_of_two_mul_add_two_le` |
| Sec. 2, Lemma 8 (, lines 681–696) | `OddSlopeMoves.lean` | `P.oddSlope_exists_move_xor_eq_zero`, `P.oddSlope_exists_xor_eq_zero_cases`, `P.oddSlope_exists_adj_xor_eq_zero` |
| Sec. 2, Lemma 9 (, lines 911–923) | `OddSlope.lean` | `P.oddSlope_forall_xor_ne_zero_cases`, `P.oddSlope_forall_adj_xor_ne_zero` |
| Sec. 2, Thm. 2 (, lines 946–952) | `OddSlope.lean` | `P.oddSlope_isPPosition_iff`, `P.oddSlope_geom_isPPosition_iff_of_le`, `P.oddSlope_geom_isPPosition_iff`, `P.oddSlope_unbounded_height_counterexample`, `P.not_forall_oddSlope_unbounded_iff`, `P.oddSlope_intended_domain_examples` |
| Sec. 3, Conj. 1 (, lines 967–972) | `ChocolateBar.lean`, `OtherCases.lean` | `Digraph.ManabeEvenSlopeConjecture`, `P.manabeEvenSlopeConjecture_isPPosition_iff`, `P.evenSlope_zero_isPPosition_iff`, `P.evenSlope_zero_zero_bound_sharp`, `P.evenSlope_unbounded_height_counterexample`, `P.not_forall_evenSlope_unbounded_iff` |
| Sec. 3, Conj. 2 (unlabelled, lines 987–992) | `ChocolateBar.lean`, `OtherCases.lean` | `P.modFourOne_printed_counterexample`, `P.not_forall_modFourOne_printed_iff`, `Digraph.ChocolateBarModFourOneConjecture`, `P.modFourOneSlope_zero_isPPosition_iff`, `P.modFourOneSlope_zero_intended_domain_examples` |

---

## Source Statement Notes

See `## Formalization Notes` for details on the height-domain bound $y \le f(x, z)$ in Theorem 2 /
Conjecture 1 and the $+1$ vs. $-1$ coordinate shift in the second conjecture of Section 3.

## 1. Explicit Height-Domain Bound $y \le f(x, z)$ in Theorem 2 and Conjecture 1

- **Source location**: `arXiv:2205.11884v1`, Section 2, Theorem 2 (,
  `mainthai.tex` lines 946–952; proof on lines 953–959), and Section 3, Conjecture 1
  (, `mainthai.tex` lines 967–972).
- **Mathematical note**: Definition 1.6 (, lines 212–219) defines the
  three-dimensional chocolate bar $CB(f, x, y, z)$ for arbitrary $x, y, z \in \mathbb{Z}_{\ge 0}$
  by giving the column at $(u, w)$ height $\min(f(u, w), y) + 1$, and Definition 1.7
  (, lines 277–283) defines the coordinate move set $\mathrm{move}_f$ on
  all triples $(x, y, z) \in \mathbb{Z}_{\ge 0}^3$. In Section 2, Lemma 1(b) (,
  lines 439–443) explicitly treats triples with $y > f(x, z)$, and Lemmas 4, 8, and 9 each explicitly include the
  hypothesis $y \le f(x, z)$ ensuring that $y + 1$ equals the actual maximum column height
  $\min(f(x, z), y) + 1$ of $CB(f, x, y, z)$. Theorem 2 (lines 946–952) omits $y \le f(x, z)$ from
  its statement while invoking Lemmas 8 and 9 on arbitrary triples in $A_k = \{\{x, y, z\}:
  x \oplus y \oplus z = 0\}$. When $y > f(x, z)$, the raw criterion $x \oplus y \oplus z = 0$ does
  not hold: for instance, at $m = 0$ ($k = 3$, $f(x, z) = \lfloor (x + z) / 3 \rfloor$) and
  $(x, y, z) = (1, 2, 3)$, one has $1 \oplus 2 \oplus 3 = 0$ and $f(1, 3) = 1 < 2 = y$, yet cutting
  along the groove $w = 1 < 3$ moves in one step to $(1, \min(2, f(1, 1)), 1) = (1, 0, 1)$, which is
  a $\mathcal{P}$-position both under $\mathrm{move}_f$ and under geometric plane cuts of
  $CB(f, 1, 2, 3)$. The same phenomenon occurs in Conjecture 1 when $y > f(x, z)$, e.g. at
  $(x, y, z) = (0, 1, 1)$ for every $a, m \in \mathbb{N}$ (moving at $w = 0 < 1$ to $(0, 0, 0)$).
- **Lean counterexamples**:
  - `Papers.arxiv_2205_11884.oddSlope_unbounded_height_counterexample` and
    `Papers.arxiv_2205_11884.not_forall_oddSlope_unbounded_iff`
    (`Papers/arxiv_2205_11884/OddSlope.lean`): verify for $m = 0$ ($k = 3$) and
    $(x, y, z) = (1, 2, 3)$ that $1 \oplus 2 \oplus 3 = 0$ while $(1, 2, 3)$ is not a
    $\mathcal{P}$-position in either `Digraph.chocolateBarDigraph (oddSlope 0)` or
    `Digraph.chocolateBarGeomDigraph` on `Digraph.chocolateBarCells (oddSlope 0) 1 2 3`.
  - `Papers.arxiv_2205_11884.evenSlope_unbounded_height_counterexample` and
    `Papers.arxiv_2205_11884.not_forall_evenSlope_unbounded_iff`
    (`Papers/arxiv_2205_11884/OtherCases.lean`): verify for all $a, m \in \mathbb{N}$ that
    $(0, 1, 1)$ satisfies the horizontal bounds of Conjecture 1 and $0 \oplus 1 \oplus 1 = 0$, yet
    is not a $\mathcal{P}$-position.
- **Sharp amended statements**:
  - `Papers.arxiv_2205_11884.oddSlope_isPPosition_iff` and
    `Papers.arxiv_2205_11884.oddSlope_geom_isPPosition_iff_of_le`
    (`Papers/arxiv_2205_11884/OddSlope.lean`): under $y \le \lfloor (x + z) / (4m + 3) \rfloor$,
    $(x, y, z)$ (and equivalently $CB(f, x, y, z)$) is a $\mathcal{P}$-position if and only if
    $x \oplus y \oplus z = 0$.
  - `Papers.arxiv_2205_11884.oddSlope_geom_isPPosition_iff`
    (`Papers/arxiv_2205_11884/OddSlope.lean`): for all $m, x, y, z \in \mathbb{N}$ with no
    restriction on $y$, the geometric chocolate bar $CB(f, x, y, z)$ is a $\mathcal{P}$-position if
    and only if $x \oplus \min(f(x, z), y) \oplus z = 0$.
  - `Digraph.ManabeEvenSlopeConjecture` (`PaperLib/Combinatorics/ImpartialGame/ChocolateBar.lean`)
    includes $y \le f(x, z)$, and `Papers.arxiv_2205_11884.evenSlope_zero_isPPosition_iff`
    (`Papers/arxiv_2205_11884/OtherCases.lean`) proves its $a = 0$ ($k = 4m + 2$) subfamily for all
    $m \in \mathbb{N}$.

---

## 2. Coordinate-Shift Sign in the Second Conjecture of Section 3 (`k = 4m + 1`)

- **Source location**: `arXiv:2205.11884v1`, Section 3 (`\section{othercases}`,
  ), unlabelled second `conjecture` environment (`mainthai.tex` lines 987–992).
- **Mathematical note**: For $k = 4m + 1$ and $f(x, z) = \lfloor (x + z) / k \rfloor$, the printed
  statement conjectures that $CB(f, x, y, z)$ is a $\mathcal{P}$-position if and only if
  $(x + 1) \oplus y \oplus (z + 1) = 0$. Even within the valid height cone $y \le f(x, z)$, this
  printed formula does not hold for any $m \in \mathbb{N}$: at $(x, y, z) = (4m, 2, 4m + 2)$, one
  has exact height equality $y = 2 = \lfloor (8m + 2) / (4m + 1) \rfloor = f(4m, 4m + 2)$ and
  $(4m + 1) \oplus 2 \oplus (4m + 3) = 0$, yet $(4m, 2, 4m + 2)$ is an $\mathcal{N}$-position (at
  $m = 0$ it moves via $w = 0 < 2$ to the terminal $\mathcal{P}$-position $(0, 0, 0)$, and for every
  $m \ge 1$ it moves via $w = 4m - 1 < 4m + 2$ to $(4m, 1, 4m - 1)$, which is a $\mathcal{P}$-position).
  The discrepancy reflects a $+1$ rather than $-1$ translation between 1-indexed bar lengths
  $(p, r) = (x + 1, z + 1)$ and 0-indexed coordinates $(x, z)$: for $x, z \ge 1$ (together with the
  terminal position $(0, 0, 0)$), the shifted condition is $(x - 1) \oplus y \oplus (z - 1) = 0$.
- **Lean counterexamples**:
  - `Papers.arxiv_2205_11884.modFourOne_printed_counterexample` and
    `Papers.arxiv_2205_11884.not_forall_modFourOne_printed_iff`
    (`Papers/arxiv_2205_11884/OtherCases.lean`): prove unconditionally for every $m \in \mathbb{N}$
    that $(4m, 2, 4m + 2)$ satisfies $2 = f(4m, 4m + 2)$ and
    $(4m + 1) \oplus 2 \oplus (4m + 3) = 0$, yet is not a $\mathcal{P}$-position in either
    `Digraph.chocolateBarDigraph (modFourOneSlope m)` or `Digraph.chocolateBarGeomDigraph`.
- **Sharp amended formulation & proved special case**:
  - `Digraph.ChocolateBarModFourOneConjecture`
    (`PaperLib/Combinatorics/ImpartialGame/ChocolateBar.lean`): states the coordinate-shifted
    conjecture $(x = 0 \wedge y = 0 \wedge z = 0) \vee (1 \le x \wedge 1 \le z \wedge
    (x - 1) \oplus y \oplus (z - 1) = 0)$ for $y \le \lfloor (x + z) / (4m + 1) \rfloor$.
  - `Papers.arxiv_2205_11884.modFourOneSlope_zero_isPPosition_iff` and
    `Papers.arxiv_2205_11884.modFourOneSlope_zero_geom_isPPosition_iff`
    (`Papers/arxiv_2205_11884/OtherCases.lean`): prove the repaired characterization unconditionally
    under standard Lean axioms for $m = 0$ ($k = 1$, $f(x, z) = x + z$) and all $x, y, z \in
    \mathbb{N}$.
