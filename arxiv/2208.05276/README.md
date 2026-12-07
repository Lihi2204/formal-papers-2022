# On $m$-Bi-Interior Ideals of an Ordered Semigroup

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Susmita Mallick**, *"On $m$-bi-interior ideals of an ordered semigroup"*, `arXiv:2208.05276v1` (2022).

## Source & Attribution

- **Title**: On $m$-bi-interior ideals of an ordered semigroup
- **Author**: Susmita Mallick (Department of Mathematics, Visva-Bharati University, Santiniketan, India)
- **Copyright**: Copyright © 2022 Susmita Mallick, retained under the Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2208.05276 (formalized version: `arXiv:2208.05276v1`, submitted 2022-08-10)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — https://creativecommons.org/licenses/by/4.0/ (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work is provided "as-is" without warranties or representations of any kind, as set forth in Section 5 of the CC BY 4.0 license (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2208_05276/` (together with `Papers/arxiv_2208_05276.lean` and this `README.md`) constitute an AI-generated formalization adapted from `arXiv:2208.05276v1`, translating its definitions, propositions, theorems, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original author is implied.

## Mathematical Scope

Every definition, lemma, proposition, and theorem of `arXiv:2208.05276v1` (Sections 1 and 2) is formalized in `namespace Papers.arxiv_2208_05276` and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiomatized pillars:

- **Carriers**: Ordered semigroups $(S, \cdot, \le)$ are modeled directly by Mathlib's `[Semigroup S]`, `[PartialOrder S]`, `[MulLeftMono S]`, and `[MulRightMono S]`. Standard Kehayopulu downward closures $(H] := \{t \in S \mid \exists h \in H,\; t \le h\}$ (note that `main.tex` line 62 has a minor typographical slip $t \in H$ for $t \in S$, confirmed as $t \in S$ by Definition 1.7 and Lemma 1.8) are represented by `(lowerClosure H : Set S)`, and $m$-fold semigroup powers $S^m$ ($m \in \mathbb{N}_+$) by `Semigroup.setMulPow (Set.univ : Set S) m`.
- **Section 1 (Introduction and preliminaries)**: Unordered bi-interior ideals (Definition 1.1), $m$-left, $m$-right, and $m$-two-sided ideals (Definition 1.2), $m$-left-simple, $m$-right-simple, and $m$-simple ordered semigroups (Definition 1.3), $m$-bi-ideals (Definition 1.4), $m$-interior ideals (Definition 1.5), $m$-quasi-ideals (Definition 1.6), $m$-regular elements and $m$-regular ordered semigroups (Definition 1.7), Kehayopulu's seven-part lower-closure calculus (Lemma 1.8), the characterization of $m$-regularity via $(RL] = R \cap L$ (Lemma 1.9), and the $(RL]$ representation of $m$-bi-ideals in $m$-regular ordered semigroups (Theorem 1.10).
- **Section 2 ($m$-Bi-interior ideals of Ordered Semigroups)**: $m$-bi-interior ideals (Definition 2.1), $m$-bi-interior-simple ordered semigroups (Definition 2.2), all nine permanence and inclusion properties of Proposition 2.3, coincidence of $m$-bi-interior ideals with $m$-bi-ideals in $m$-simple ordered semigroups (Theorem 2.4), $(AC]$ and $(CA]$ constructions from one-sided $m$-ideals (Theorem 2.5), characterization of $m$-bi-interior-simple ordered semigroups via $(S^m a S^m] \cap (a S^m a] = S$ (Theorem 2.6), characterization of $m$-regularity via $B \cap I \cap L \subseteq (BIL]$ (Theorem 2.7), coincidence of $m$-ideals and $m$-interior ideals under $m$-regularity (Theorem 2.8), characterization of $m$-regularity via $(B S^m B] \cap (S^m B S^m] = B$ (Theorem 2.9), and the $(RL]$ characterization of $m$-bi-interior ideals in $m$-regular ordered semigroups (Theorem 2.10).

## Module Mapping

| Source section (`arXiv:2208.05276v1`) | Lean module | Main contents |
|:--- |:--- |:--- |
| Section 1 (Defs 1.1–1.7, Lemma 1.8) & Section 2 (Defs 2.1–2.2) | `Papers/arxiv_2208_05276/Defs.lean` | Ideal, simplicity, and $m$-regularity predicates; lower-closure calculus (Lemma 1.8) |
| Section 1 (Lemma 1.9, Theorem 1.10) | `Papers/arxiv_2208_05276/Preliminaries.lean` | Principal $m$-ideals; Lemma 1.9 and Theorem 1.10 |
| Section 2 (Prop 2.3, Theorems 2.4–2.10) | `Papers/arxiv_2208_05276/BiInteriorIdeals.lean` | Properties (Proposition 2.3), simplicity and $m$-regularity characterizations (Theorems 2.4–2.10) |
| Section 2 (Prop 2.3(9) note, Remark p. 4, domain witnesses) | `Papers/arxiv_2208_05276/Counterexamples.lean` | Counterexample for Prop 2.3(9), separation of $m$-bi-interior and $m$-bi-ideals, non-commutative ordered semigroup witnesses |
| Umbrella export | `Papers/arxiv_2208_05276.lean` | Public re-export of all paper modules |

## Formalization Notes

### Proposition 2.3(9) (`main.tex` lines 237–239): Omitted Nonemptiness Condition on $B \cap T$

- **Source location**: Section 2, Proposition 2.3, item 9 (`main.tex` lines 237–239; proof at lines 312–318) in `arXiv:2208.05276v1`.
- **Source statement**: *"If $T$ be an $m$-right ideal of $S$ and $B$ be an $m$-bi-interior ideal of $S$ then $B \cap T$ is an $m$-bi-interior ideal of $S$."*
- **Note**: Definition 2.1 (`main.tex` lines 190–194) defines an $m$-bi-interior ideal to be a *non-empty* subset $B \subseteq S$ satisfying $(B S^m B] \cap (S^m B S^m] \subseteq B$ and $(B] = B$. Earlier in the same proposition, item 3 (`main.tex` lines 216–217) explicitly includes the condition *"provided the intersection is non-empty"* for the intersection $A \cap B$ of two $m$-bi-interior ideals, whereas item 4 ($R \cap L$ for an $m$-right ideal $R$ and an $m$-left ideal $L$) needs no extra condition because $r^m l^m \in R \cap L$ guarantees $R \cap L \neq \emptyset$. In item 9, however, an $m$-right ideal $T$ and an $m$-bi-interior ideal $B$ (for instance, a second $m$-right ideal) can be disjoint on a non-degenerate ordered semigroup, yielding $B \cap T = \emptyset$.
- **Lean counterexample**: In `Papers/arxiv_2208_05276/Counterexamples.lean`, `Papers.arxiv_2208_05276.LeftZeroOrd3` equips the 3-element carrier $\{0, 1, 2\}$ with left-zero multiplication $x \cdot y = x$ and the non-discrete compatible partial order $0 < 1$ (with $2$ incomparable to $0$ and $1$). For every $m \in \mathbb{N}_+$, $T = \{0, 1\}$ is a proper $m$-right ideal (`Papers.arxiv_2208_05276.LeftZeroOrd3.isMRightIdeal_zero_or_one`) and $B = \{2\}$ is a proper $m$-bi-interior ideal (`Papers.arxiv_2208_05276.LeftZeroOrd3.isMBiInteriorIdeal_eq_two`), while $B \cap T = \emptyset$ fails Definition 2.1 (`Papers.arxiv_2208_05276.not_isMBiInteriorIdeal_inter_leftZeroOrd3` and `Papers.arxiv_2208_05276.not_forall_isMBiInteriorIdeal_inter_isMRightIdeal`).
- **Formalized statement**: Adding the nonemptiness hypothesis `(hBT : (B ∩ T).Nonempty)` (matching Proposition 2.3(3)) yields the sharp theorem `Papers.arxiv_2208_05276.IsMBiInteriorIdeal.inter_isMRightIdeal` in `Papers/arxiv_2208_05276/BiInteriorIdeals.lean`.
