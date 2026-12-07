# A New Statistic on Dyck Paths for Counting 3-Dimensional Catalan Words (`arXiv:2205.09686v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2205.09686v1` (published in *Discrete Mathematics*, 2023).

## Formalization Notes

This note records minor boundary-clause adjustments and proof-prose discrepancies identified while
formalizing `arXiv:2205.09686v1` in Lean 4. None of the paper's main enumerative theorems,
propositions, corollaries, or summary table entries are affected.

---

### 1. Boundary Clauses in Observation 3.2 (`main.tex:391–396`)

**Source phrasing.** For $D \in \mathcal{D}_n^{r,s}$ with $x = x(D)$ and $y = y(D)$,
Observation 3.2 states:
- In bullet 1 (case $y = 0$), *"when $y = 0$, the first occurrence of $u$ is in position $r$."*
- In bullet 2 (case $x = \#d$), *"when $x$ is the number of downs in $M^*_D$, the last occurrence
  of $d$ is in position $n - s$."*

**Formalization note.** When the unique $*$ in $M^*_D$ occurs at the very beginning (for $y = 0$,
$r = 1$) or at the very end (for $x = \#d$, $s = 1$), the first step is $*$ rather than $u$ (or
$M^*_D$ contains no $u$'s at all when $n = 2$), and symmetrically the last step is $*$ rather than
$d$. For instance:
- $D = udud \in \mathcal{D}_2^{1,1}$ has $M^*_D = *$, $y(D) = 0$, $x(D) = 0 = \#d$, and contains
  neither $u$ nor $d$ (`obsRS_bullet1_counterexample_no_up`).
- $D = uduududd \in \mathcal{D}_4^{1,2}$ has $M^*_D = *ud$, $y(D) = 0$, $r = 1$, and its first
  occurrence of $u$ is in position $2 \ne r = 1$ (`obsRS_bullet1_counterexample`).
- $D = uududdud \in \mathcal{D}_4^{2,1}$ has $M^*_D = ud*$, $x(D) = 1 = \#d$, $s = 1$, and its
  last occurrence of $d$ is in position $2 \ne n - s = 3$ (`obsRS_bullet2_counterexample`).

Notice that the analogous two-star criterion in Lemma 5.2 (`main.tex:680–682`) already states the
boundary conditions in the exact form *"starts with $u$ or $*$ (if $y_1 = 0$)"* and *"ends with
$d$ or $*$ (if $x_2 = \#d$)"*. Adopting the same convention in Observation 3.2 — namely, for
$y = 0$ that the first occurrence of $u$ or $*$ in $M^*_D$ is in position $r$ (in particular $*$
in position $1$ when $r = 1$), and for $x = \#d$ that the last occurrence of $d$ or $*$ in $M^*_D$
is in position $n - s$ (in particular $*$ in position $n - 1$ when $s = 1$) — holds unconditionally
for all $r, s \ge 1$ and $D \in \mathcal{D}_n^{r,s}$, and is formalized in `obsRS_repaired`
(`Papers/arxiv_2205_09686/SingleStarObs.lean`).

---

### 2. Second-Case Inverse Indices in the Proof of Lemma 5.3 (`main.tex:750–751`)

**Source phrasing.** In the proof of Lemma 5.3, when $x_1(D) \ge y_2(D) + 2$, `main.tex:736`
derives the exact relations between the step counts of $M^*_D$ and the pre-insertion word
$\overline{M}$:
$$x_1(D) = \overline{x}_1 + 2, \quad y_1(D) = \overline{y}_1, \quad
  x_2(D) = \overline{x}_2 + 2, \quad y_2(D) = \overline{y}_2.$$
Later, when describing the inverse map on `main.tex:750–751` in the case $x_1(D) \ge y_2(D) + 2$,
the prose writes:
- *"Delete the $(x_2(D)+2)$th $d$ and the $(x_1(D)+1)$th $d$."*
- *"Delete the $(y_2(D)+1)$th $u$. and the $(y_1(D)+2)$th $u$."*

**Formalization note.** Adding $+2$ and $+1$ to $x_2(D)$ and $x_1(D)$ goes in the forward rather
than inverse direction (for example, when $x_2(D) = \#d$, $M^*_D$ has no $(x_2(D)+2)$th $d$; in
the second worked example on `main.tex:769` with $M^*_D = uuh*u*ddhd$, $x_1(D) = 2$, $x_2(D) = 3$,
and $\#d = 3 < x_2(D) + 2 = 5$). Using $\overline{x}_i = x_i(D) - 2$ and $\overline{y}_i = y_i(D)$
from `main.tex:736` to undo Steps (4)–(1) in reverse order deletes (in 1-indexed positions in
$M^*_D$) the $(y_1(D)+1)$th and $(y_2(D)+2)$th $u$'s together with the $(x_1(D)-1)$th and
$x_2(D)$th $d$'s. This inverse is formalized as `invL4Type1Mbar` in `FourTypes1Fwd.lean` and
verified to be two-sided inverse to the forward construction in `dyckFourType1Equiv`
(`FourTypes1Inv.lean`), giving the stated count $\binom{n-5}{2} M_{n-7}$ (`l4Type1`).

---

### 3. Numerical Typo in Example 5.6 (`main.tex:801`)

**Source phrasing.** In the worked example immediately following Lemma 5.5 (`main.tex:799–802`),
for $n = 11$ and $M = huudhd \in \mathcal{M}_6$, the text constructs $M^* = u*huu*dhdd$ and
writes *"we see $L(D) = 1$, $x_1(D) = 1$, and $y_2(D) = 0$."*

**Formalization note.** Because $M^* = u*huu*dhdd$ has two $*$ steps with
$r_2 = s_2 = r_6 = s_6 = 1$, the path $D = \theta(M^*) \in \widehat{\mathcal{D}}_{11}$ satisfies
$L(D) = \binom{2}{1}\binom{2}{1} = 4$ rather than $1$. This is verified in `example_L4Type2_n11`
(`Papers/arxiv_2205_09686/FourTypes2.lean`).

## Source & Attribution

- **Title**: *A new statistic on Dyck paths for counting 3-dimensional Catalan words*
- **Author(s)**: Kassie Archer, Christina Graves
- **Copyright**: Copyright © 2023 Kassie Archer, Christina Graves (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.09686 (`arXiv:2205.09686v1`); DOI: https://doi.org/10.1016/j.disc.2022.113247; *Discrete Mathematics*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

*(Note: In the arXiv metadata record, the second author's surname appears as `Gravies`; in the
TeX source `main.tex` it is **Christina Graves**.)*

## Mathematical Scope

All compiled definitions, observations, lemmas, propositions, theorems, corollaries, bijections,
figures, tables, and worked examples in `arXiv:2205.09686v1` are formalized and proved in Lean 4
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` and
zero custom axioms. Open enumerative questions discussed in Section 1 (`main.tex:143–149`, closed
form for $\sum_{D \in \mathcal{D}_n} L(D) \cdot 2^{h(D)}$ and general $k$) and Section 6
(`main.tex:900–907`, closed form for two-star paths with $L(D) = 6$) are represented by their
concrete carriers, structural decompositions, and verified small-$n$ evaluations.

For boundary-clause adjustments and minor prose notes recorded during formalization, see
`## Formalization Notes`.

## Module Overview

Umbrella entry point: `Papers/arxiv_2205_09686.lean` (`namespace Papers.arxiv_2205_09686`).

| Module | Scope |
| :--- | :--- |
| `DyckBlocks.lean` | Semilength-$n$ Dyck paths `DyckPathN`, step-pair counts `rStep` / `sStep`, and alternating $(U, D)$ block encoding. |
| `DyckStats.lean` | Ascent/descent cumulative sequences `ascentSeq`, `descentSeq`, return count `returnsCount`, statistic $L(D)$ (`lStat`), and level sets `dyckWithL`. |
| `MotzkinWords.lean` | List Motzkin words `MotzkinListWord`, modified Motzkin words `StarMotzkinWord` on $\{h, u, d, *\}$, star indices, reversal $M^R$, and Motzkin ballot paths `MotzkinBallotPath` ($\mathcal{T}_{n,k}$). |
| `StarBijection.lean` | Explicit bijection $\theta : \mathcal{M}^*_{n-1} \simeq \mathcal{D}_n$ (`starMotzkinEquivDyck`), star-position product formula `lStat_eq_prod_star_positions`, and single-/two-star predicates. |
| `WordOps.lean` | Order-statistics indexing (`nthIndex`), insertion/deletion before/after the $m$-th matching step, and prefix-count lemmas. |
| `MotzkinBallot.lean` | First-return decomposition, recurrence, and formal power series generating function for $T_{n,k}$ (`motzkinBallotSeries_eq`), plus the $(P_r, P_s)$ ballot split (`prPsEquiv`) and `exBreakM`. |
| `CatalanWords.lean` | 3-dimensional Catalan words `CatalanWord3`, projection subwords, fiber bijection `catalanWord3SubwordEquiv` of cardinality $L(D)$, $n=3$ figure checks (`figure_catWord_lStat_and_total`, `figure_catWord_words`), and $n=15$ worked example (`example_RSEx`). |
| `SingleStarObs.lean` | $L=1$ bijection and enumeration (`dyckWithLOneEquivMotzkin`, `theoremL1`, `figure_L1`), single-star step characterization (`obsRS_repaired`), boundary counterexamples, and $n=11$ worked example (`example_obsRS_n11`). |
| `SingleStarHit2.lean` | Two-return single-star bijection onto $\mathcal{T}_{n-2, r+s-1}$ (`rSHit2Equiv`, `rSHit2`), $h(D) \in \{1, 2\}$ dichotomy, and $n=15$ worked example (`example_RSHit2_n15`). |
| `SingleStarHit1.lean` | One-return single-star bijection (`rSHit1Equiv`) and enumeration (`rSHit1`, `rSHit1_range`). |
| `SingleStarEnum.lean` | Total enumeration of $\mathcal{D}_n^{r,s}$ (`oneterm`, `oneterm_of_add_two_le`), $(r+s)$-invariance, formal power series generating function (`oneterm_series`), and 8-path $n=24$ worked example (`figure_RSEx2`). |
| `PrimeL.lean` | Prime-$p$ factorization of $L(D)$, $L=2$ enumeration/series/Motzkin bijection (`theoremL2`, `theoremL2_series`, `dyckWithLTwoEquivMotzkin`), $n=6$ figure check (`figure_L2`), and odd-prime enumeration/series (`theoremLp`, `theoremLp_series`). |
| `TwoStarCriteria.lean` | Four-condition characterization of $\widehat{\mathcal{D}}_n$ on $M^*_D$ (`IsTwoStarFourCriteria`, `isDyckTwoStarFour_dyckOfStarMotzkin_iff`, `isDyckTwoStarFour_iff_criteria`), order bounds, and $n=11$ worked example (`example_twoStarFour_n11`). |
| `FourTypes1.lean` | Shared word-surgery and matched-$(u, d)$ insertion/deletion lemmas for $\widehat{\mathcal{D}}_n$. |
| `FourTypes1Fwd.lean` | Forward word construction `buildL4Type1Word` and specification for Type 1 ($x_1(D) \notin \{y_2(D), y_2(D)+1\}$). |
| `FourTypes1Inv.lean` | Inverse map, equivalence `dyckFourType1Equiv`, enumeration `l4Type1`, and $n=11$ worked examples (`example_L4Type1_n11`). |
| `FourTypes2.lean` | Equivalence `dyckFourType2Equiv`, enumeration `l4Type2`, and $n=11$ worked example (`example_L4Type2_n11`) for Type 2 ($x_1(D) = 1, y_2(D) = 0$). |
| `FourTypes3.lean` | Equivalence `dyckFourType3Equiv`, enumeration `l4Type3`, and $n=11$ worked examples (`example_L4Type3_n11`) for Type 3 ($x_1(D) = y_2(D)+1 \ge 2$). |
| `FourTypes4.lean` | Equivalence `dyckFourType4Equiv`, enumeration `l4Type4` (plus $n=3$ boundary path), and $n=11$ worked examples (`example_L4Type4_n11`) for Type 4 ($x_1(D) = y_2(D)$). |
| `CompositeL.lean` | Four-type partition of $\widehat{\mathcal{D}}_n$, complete enumeration of $|\mathcal{D}_n^4|$ (`thm_L4`, `thm_L4_of_seven_le`), $L=6$ decomposition and single-star counts, summary table check (`figure_tableL_rows`), $L=6$ base count (`card_dyckWithLSix_four`), return-weighted sums, and `paper_end_to_end_witness`. |

## Source-to-Lean Correspondence (`arXiv:2205.09686v1`)

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| §1, 3D Catalan words $\mathcal{C}_n$, subwords $D_{xy}, D_{yz}$, fiber size $L(D)$ (`L109–125`) | `CatalanWord3`, `subwordXY`, `subwordYZ`, `lStat`, `catalanWord3SubwordEquiv`, `card_catalanWord3_subword_eq_lStat`, `card_catalanWord3_subwordXY_eq_subwordYZ`, `subword_example_n4` | `DyckStats.lean`, `CatalanWords.lean` |
| Figure 1 (`L127–140`) | `figure_catWord_lStat_and_total`, `figure_catWord_words` | `CatalanWords.lean` |
| Equation (1) (`L143–146`) | `returnsCount`, `returnWeightedLStatSum`, `returnWeightedLStatSum_small` | `DyckStats.lean`, `CompositeL.lean` |
| Question 1.1 & Figure 2 (`L149–165`) | `dyckWithL`, `figure_tableL_rows`, `card_dyckWithLSix_four` | `DyckStats.lean`, `CompositeL.lean` |
| Definition 2.1 ($\mathrm{Asc}(D), \mathrm{Des}(D), r_i, s_i$, `L175–185`) | `DyckPathN`, `card_dyckPathN`, `rStep`, `sStep`, `ascentSeq`, `descentSeq`, `rStep_eq_sub_of_mem_ascentSeq`, `sStep_eq_sub_of_mem_descentSeq` | `DyckBlocks.lean`, `DyckStats.lean` |
| Figure 3 & Examples 2.2, 2.4 (`L199–257`) | `example_RSEx` | `CatalanWords.lean` |
| Definition 2.3 (`L226–237`) | `dyckOfStarMotzkin`, `starMotzkinOfDyck`, `starMotzkinEquivDyck`, `lStat_eq_prod_star_positions`, `lStat_eq_one_iff_count_star_zero` | `StarBijection.lean`, `SingleStarObs.lean` |
| Theorem 3.1 (`L268–275`) | `dyckWithLOneEquivMotzkin`, `theoremL1`, `card_dyckWithL_zero_one` | `SingleStarObs.lean` |
| Figure 4 (`L279–379`) | `figure_L1` | `SingleStarObs.lean` |
| Observation 3.2 (`L391–396`) | `IsDyckSingleStar`, `dyckSingleStar`, `xStat`, `yStat`, `obsRS_repaired`, `obsRS_bounds_of_singleStar`, `obsRS_bullet1_counterexample`, `obsRS_bullet1_counterexample_no_up`, `obsRS_bullet2_counterexample` | `StarBijection.lean`, `SingleStarObs.lean`, `SingleStarHit2.lean` |
| Example 3.3 ($D \in \mathcal{D}_{11}^{4,2}$, `L399–410`) | `example_obsRS_n11` | `SingleStarObs.lean` |
| Lemma 3.4 (`L419–434`) | `MotzkinBallotPath`, `motzkinBallot`, `motzkinBallot_succ_succ`, `motzkinBallotSeries_eq` | `MotzkinWords.lean`, `MotzkinBallot.lean` |
| Definition 3.5 (`L439–440`) & Example 3.6 (`L446–450`) | `prPsEquiv`, `exBreakM` | `MotzkinBallot.lean` |
| Lemma 3.7 (`L456–469`) & Example 3.8 (`L473–479`) | `rSHit2Equiv`, `rSHit2`, `example_RSHit2_n15` | `SingleStarHit2.lean` |
| Lemma 3.9 (`L484–508`) | `returnsCount_eq_one_or_two_of_starCount_one`, `rSHit1Equiv`, `rSHit1`, `rSHit1_range` | `SingleStarHit2.lean`, `SingleStarHit1.lean` |
| Example 3.10 & Figure 5 (`L512–543`) | `figure_RSEx2` | `SingleStarEnum.lean` |
| Proposition 3.11 (`L548–554`) | `oneterm`, `oneterm_of_add_two_le`, `oneterm_lt`, `card_dyckSingleStar_eq_of_add_eq` | `SingleStarEnum.lean` |
| Corollary 3.12 (`L560–562`) | `oneterm_series` | `SingleStarEnum.lean` |
| Theorem 4.1 (`L569–586`) | `dyckWithLTwoEquiv`, `dyckWithLTwoEquivMotzkin`, `theoremL2`, `card_dyckWithL_zero_two`, `card_dyckWithL_one_two`, `card_dyckWithL_two_two`, `card_dyckWithL_three_two`, `theoremL2_series` | `PrimeL.lean` |
| Figure 6 (`L588–639`) | `figure_L2` | `PrimeL.lean` |
| Theorem 4.2 (`L643–649`) | `choose_eq_prime_iff`, `lStat_eq_prime_iff`, `dyckWithLOddPrimeEquiv`, `theoremLp`, `theoremLp_of_add_two_le`, `theoremLp_lt`, `theoremLp_series` | `PrimeL.lean` |
| Example 5.1 ($D \in \widehat{\mathcal{D}}_{11}$, `L663–673`) | `IsDyckTwoStarFour`, `dyckTwoStarFour`, `x1Stat`, `y1Stat`, `x2Stat`, `y2Stat`, `example_twoStarFour_n11` | `StarBijection.lean`, `TwoStarCriteria.lean` |
| Lemma 5.2 (`L677–692`) | `IsTwoStarFourCriteria`, `isDyckTwoStarFour_dyckOfStarMotzkin_iff`, `isDyckTwoStarFour_iff_criteria`, `twoStarFour_y1_lt_x1_of_ne`, `twoStarFour_y2_lt_x2_of_ne` | `TwoStarCriteria.lean` |
| Lemma 5.3 (`L707–754`) & Example 5.4 (`L759–770`) | `dyckFourType1Equiv`, `l4Type1`, `l4Type1_lt_seven`, `example_L4Type1_n11` | `FourTypes1Fwd.lean`, `FourTypes1Inv.lean` |
| Lemma 5.5 (`L772–797`) & Example 5.6 (`L799–802`) | `dyckFourType2Equiv`, `l4Type2`, `l4Type2_lt_five`, `example_L4Type2_n11` | `FourTypes2.lean` |
| Lemma 5.7 (`L804–837`) & Example 5.8 (`L839–842`) | `dyckFourType3Equiv`, `l4Type3`, `l4Type3_lt_seven`, `example_L4Type3_n11` | `FourTypes3.lean` |
| Lemma 5.9 (`L844–873`) & Example 5.10 (`L876–879`) | `dyckFourType4Equiv`, `l4Type4`, `l4Type4_three`, `l4Type4_other_small`, `example_L4Type4_n11` | `FourTypes4.lean` |
| Theorem 5.11 (`L881–886`) | `dyckTwoStarFourPartitionEquiv`, `card_dyckTwoStarFour`, `card_dyckTwoStarFour_of_four_le`, `lStat_eq_four_iff`, `dyckWithLFourEquiv`, `thm_L4`, `thm_L4_of_seven_le`, `card_dyckWithL_three_four`, `card_dyckWithL_lt_three_four` | `CompositeL.lean` |
| §6 Remarks on $L(D) = 6$ (`L889–907`) & End-to-end witness | `IsDyckTwoStarSix`, `isDyckTwoStarSix_iff_rs`, `lStat_eq_six_iff`, `dyckWithLSixEquiv`, `card_dyckSingleStar_one_five`, `card_dyckSingleStar_two_two`, `paper_end_to_end_witness` | `CompositeL.lean` |
