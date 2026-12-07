# Sequents, Barcodes, and Homology (`arXiv:2208.01450v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, worked examples, lemmas, and theorems of
*Sequents, barcodes, and homology* by Saugata Basu, Negin Karisani, and Laxmi Parida
(`arXiv:2208.01450v1`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

The notes below record four minor formula and endpoint discrepancies encountered while formalizing
Saugata Basu, Negin Karisani, and Laxmi Parida, *Sequents, barcodes, and homology*
(`arXiv:2208.01450v1`, `main.tex`). In each case we cite the exact
compiled TeX location in `arXiv:2208.01450v1`, describe the mathematical nuance, reference a
compiling Lean counterexample on carriers satisfying all standing assumptions of the paper, and
identify the repaired Lean declaration.

---

### 1. Reversed Inequality Direction in Filtration II (Section 2.2, Definition 2.9, `main.tex` line 692)

- **Source location (`arXiv:2208.01450v1`)**: Section 2.2, Definition 2.9 (Filtration II,
  `main.tex` lines 683–705).
- **Note**: Lines 688–692 define
  $$\mathcal{S}''_t([[\cdot]]) = \left\{ (\Gamma \vdash \Delta) \in \mathcal{S} \;\middle|\; m\left(\bigcup_{a \in \Gamma} [[a]]^c \cup \bigcup_{x \in \Delta} [[x]]\right) \le 1 - t \right\},$$
  and lines 698–703 state that $\mathcal{S}''_1([[\cdot]]) = \mathcal{S}$ and
  $\mathcal{S}''_t([[\cdot]]) \subseteq \mathcal{S}''_{t'}([[\cdot]])$ for $0 \le t \le t' \le 1$.
  Because $\bigcup_{a \in \Gamma} [[a]]^c \cup \bigcup_{x \in \Delta} [[x]]$ is the truth set of the
  sequent $\Gamma \vdash \Delta$ (Remark 1, `main.tex` line 525), the direction $\le 1 - t$
  shrinks rather than grows as $t$ increases from $0$ to $1$: at $t = 1$ it requires measure $\le 0$
  rather than $\ge 0$, and it reverses the birth thresholds computed in the Section 2.3 worked
  example (`main.tex` lines 714–766). The intended threshold is $\ge 1 - t$ (equivalently,
  counterexample-set measure $m(\bigcap_{a \in \Gamma} [[a]] \setminus \bigcup_{x \in \Delta} [[x]])
  \le t$).
- **Counterexamples in Lean**:
  `Papers.arxiv_2208_01450.filtrationIILiteralSet_unitOne_ne_univ` and
  `Papers.arxiv_2208_01450.not_monotone_filtrationIILiteralSet` (in `Sequents.lean`), evaluated on
  the five-point probability space `(Fin 5, exampleMeasure)` and four-variable data map
  `exampleDataMap` from Section 2.3.
- **Amended formalization**: `Papers.arxiv_2208_01450.filtrationII` (in `Sequents.lean`) uses
  $1 - t \le m(\mathrm{truthSet}(s))$, establishing `filtrationII_sets_unitOne`, monotonicity,
  closed entry thresholds (`hasClosedEntry_filtrationII`), and all birth times and barcode intervals
  of Section 2.3.

---

### 2. Omitted $\mathcal{F}_\delta$-Membership Hypothesis in Lemma 2.1 (Section 2.4.2, `main.tex` lines 898–906)

- **Source location (`arXiv:2208.01450v1`)**: Section 2.4.2, Lemma 2.1
  (`main.tex` lines 898–906; proof at lines 908–972).
- **Note**: Lemma 2.1 states that under the hypotheses of Theorem 5,
  there exists $C = C(\mathrm{card}(V_A \cup V_S), \varepsilon, \delta) > 0$ such that *for any
  sequent $s = (\Gamma \vdash \Delta)$*,
  $|t(s, [[\cdot]]) - t(s, [[\cdot]]')| \le C \cdot \mathsf{data\text{-}dist}([[\cdot]], [[\cdot]]')$.
  However, line 949 of the proof invokes $q = m(\bigcap_{a \in \Gamma} [[a]]) \ge \delta \cdot
  \varepsilon$, which relies on $s$ belonging to the $\delta$-significant sequent set of
  $\mathcal{F}_\delta([[\cdot]])$ (`main.tex` lines 861–872). When $|\Gamma| \ge 2$ and $s$ does not
  appear in $\mathcal{F}_\delta([[\cdot]])$, $m(\bigcap_{a \in \Gamma} [[a]])$ can be arbitrarily
  small (while positive) even for $\varepsilon$-granular data maps sharing the same
  $\mathcal{F}_\delta$ sequent set, so no uniform Lipschitz constant $C$ holds over all $s \in
  \mathcal{S}$. Note that the proof of Theorem 5 (`main.tex` line 980) applies Lemma 2.1 exclusively
  to $s \in \mathcal{S}_\delta$, so Theorem 5 itself holds unconditionally as stated.
  (Separately, lines 919 and 935 write $t(s, [[\cdot]]) = p / q$ in place of $1 - p / q$; since
  $|(1 - p / q) - (1 - p' / q')| = |p / q - p' / q'|$, the difference bound is unchanged.)
- **Counterexample in Lean**:
  `Papers.arxiv_2208_01450.not_forall_sequent_abs_sequentBirthTime_sub_le` (in `Stability.lean`),
  constructing on the unit-interval Lebesgue probability space $([0, 1], \mathrm{volume})$ a family
  of $(1/4)$-granular data maps on $V_A = \mathrm{Fin}\,2$, $V_S = \mathrm{Fin}\,1$ with identical
  $(1/2)$-significant sequent sets and positive antecedent measure $\eta > 0$ where
  $|t(s, D) - t(s, D')| = 1$ while $\mathsf{data\text{-}dist}(D, D') = \eta \to 0$.
- **Amended formalization**: `Papers.arxiv_2208_01450.abs_sequentBirthTime_sub_le` (and explicit
  constant version `abs_sequentBirthTime_sub_le_two_div` in `Stability.lean`) restricts $s$ to
  sequents appearing in $\mathcal{F}_\delta(D)$, from which Theorem 5
  (`Papers.arxiv_2208_01450.barcodeDist_filtrationDelta_le`) follows without additional
  assumptions.

---

### 3. Chain Suspension Direction and Surviving-Bar Endpoint Convention in Section 3 (Definition 3.1 and Theorem 7, `main.tex` lines 1128–1134, 1186–1197)

- **Source location (`arXiv:2208.01450v1`)**: Section 3, Definition 3.1 (chain suspension, `main.tex`
  lines 1110–1113, 1128–1134) and Theorem 7 (`main.tex` lines 1176–1197).
- **Note**:
  1. *Chain suspension direction*: Lines 1111–1133 define $\widetilde{\Delta}(c_p)$ for
     $c_p = (s_0 \prec s_1 \prec \cdots \prec s_p)$ by suspending inductively at the top element
     $s_{i + 1}$ ($\widetilde{\Delta}(c_{i + 1}) = \Sigma(\widetilde{\Delta}(c_i) \sqcup
     \{s_{i + 1}\}, \{s_{i + 1}\})$, with index range written $0 < i < p$ for $0 \le i < p$). Under
     this bottom-up order, when a strictly smaller element $q \prec p$ enters the poset so that
     $c = (p \prec \cdots)$ embeds into $d = (q \prec p \prec \cdots)$, $\widetilde{\Delta}(c)$ is a
     retract of $\widetilde{\Delta}(d)$ on $\mathrm{H}_1$ rather than mapping to $0$ as stated on
     lines 1179–1184; consequently, the homology class born with $p$ does not die at the death time
     of $p$. Suspending chains from top to bottom (starting at $s_p$ and suspending successively as
     smaller elements are prepended) embeds $\widetilde{\Delta}(c)$ as the nullhomotopic equator of
     $\widetilde{\Delta}(d)$, matching lines 1179–1184 verbatim.
  2. *Finite-death $[t, t')$ vs. surviving $[t, 1]$ intervals*: Line 1194 writes $(p, I_p) \in
     \mathrm{barcode}(\mathcal{F})$ with $I_p = [t, t']$ and concludes $\mu_i^{t, t'}
     (\widetilde{\Delta}(\mathcal{F})) > 0$. As noted in Remark 3 (`main.tex` line 575),
     finite-death poset bars in right-continuous filtrations are half-open intervals
     $I_p = [t, t')$ ($t < t' \le 1$), for which the induced homology class dies at $t'$ and gives
     $\mu_1^{t, t'}(\widetilde{\Delta}(\mathcal{F})) > 0$; whereas if $I_p = [t, 1]$ is closed at
     $1$ ($p \in \mathrm{Min}(P_1)$), $p$ remains minimal through the end of the filtration $[0, 1]$
     so its homology class never dies on $[0, 1]$, giving $\mu_1^{t, \infty}
     (\widetilde{\Delta}(\mathcal{F})) > 0$ while $\mu_i^{t, 1}(\widetilde{\Delta}(\mathcal{F})) =
     0$ for all $i \ge 0$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2208_01450.bottomUp_fin3_multiplicity_eq_zero` (in `BarcodeEmbedding.lean`): on
    the 3-element chain $\mathrm{Fin}\,3$ ($0 < 1 < 2$, unique maximal element $p_0 = 2$) with
    $P_u = \{2\}$ on $[0, 1/3)$, $\{1, 2\}$ on $[1/3, 2/3)$, and $\{0, 1, 2\}$ on $[2/3, 1]$,
    $I_1(\mathcal{F}) = [1/3, 2/3)$ is nonempty while $\mu_i^{1/3, 2/3} = 0$ for all $i \ge 0$ under
    the literal bottom-up chain suspension.
  - `Papers.arxiv_2208_01450.fin2SurvivingFiltration_multiplicity_coe_one_eq_zero` (in
    `BarcodeEmbedding.lean`): on $\mathrm{Fin}\,2$ ($0 < 1$, unique maximal element $p_0 = 1$) with
    $P_u = \{1\}$ on $[0, 1/2)$ and $\{0, 1\}$ on $[1/2, 1]$, $I_0(\mathcal{F}) = [1/2, 1]$ while
    the finite-death multiplicity $\mu_i^{1/2, 1} = 0$ vanishes for all $i \ge 0$.
- **Amended formalization**: `Papers.arxiv_2208_01450.suspendedChainFunctor` (in
  `SuspendedOrderComplex.lean`) uses top-down chain suspension, and
  `Papers.arxiv_2208_01450.persistentMultiplicity_suspendedFiltration_pos_of_Ico`,
  `Papers.arxiv_2208_01450.persistentMultiplicity_suspendedFiltration_top_pos_of_Icc`, and
  `Papers.arxiv_2208_01450.exists_persistentBarcode_of_mem_posetBarcode` (in
  `BarcodeEmbedding.lean`) establish the embedding of both half-open $[t, t')$ bars and surviving
  $[t, 1]$ bars in degree $i = 1$.

---

### 4. Diagonal Index Boundary $t = s$ in $N_p^{s, t}(\mathcal{F})$ (Definition A.7 and Example A.1, `main.tex` lines 1602, 1736, 1775–1780)

- **Source location (`arXiv:2208.01450v1`)**: Appendix A.4, Definition A.7 ($N_p^{s, t}(\mathcal{F})$,
  `main.tex` line 1602), Remark 9(b) (`main.tex` line 1621), Definition A.9 (persistent multiplicity
  and barcode, `main.tex` line 1666), and Example A.1 (height-filtered 2-torus, `main.tex` lines
  1736, 1774–1780).
- **Note**: Line 1602 defines
  $N_p^{s, t}(\mathcal{F}) = \bigcup_{s' < s \le t' < t} (i_p^{s, t'})^{-1}(\mathrm{H}_p^{s', t'}
  (\mathcal{F}))$ for $s \le t$. For $s < t$, taking $t' = s$ includes $\bigcup_{s' < s}
  \mathrm{H}_p^{s', s}(\mathcal{F})$ (the classes born strictly before $s$, matching Remark 9(b),
  `main.tex` line 1621). At the diagonal $t = s$, however, no $t'$ satisfies $s \le t' < s$, so the
  literal index range is empty ($N_p^{s, s} = 0$, proved in general as
  `Papers.arxiv_2208_01450.birthDeathSubmoduleN_self` in `PersistentHomology.lean`) while
  $M_p^{s, s} = \bigcup_{s' < s} \mathrm{H}_p^{s', s}$.
  In Example A.1 on the height-filtered 2-torus, this makes $N_1^{t_4, t_4} = 0 \ne
  \mathrm{H}_1(S_{< t_4}) = M_1^{t_4, t_4}$ at $t = t_4$ (whereas line 1736 states equality for
  $t_4 \le t < \infty$) and gives $\mu_0^{s, s}(\mathcal{F}) = 1$ for every $s > t_0$, making the
  unrestricted set $\mathcal{B}_0(\mathcal{F})$ infinite rather than $\{(t_0, +\infty, 1)\}$ (lines
  1775, 1780). Including $\sum_{s' < s} \mathrm{H}_p^{s', s}(\mathcal{F})$ in $N_p^{s, t}$ (as
  described in Remark 9(b), equivalently restricting finite-death bars in $\mathcal{B}_p$ to
  $s < t$) makes $N_p^{s, s} = M_p^{s, s}$ so $\mu_p^{s, s} = 0$ everywhere on the diagonal and
  recovers all identities of Example A.1.
- **Counterexamples in Lean**:
  `Papers.arxiv_2208_01450.birthDeathSubmoduleN_ne_M_one_torusT4_self` and
  `Papers.arxiv_2208_01450.infinite_persistentBarcode_torusHeightPersistence_zero` (in
  `TorusExample.lean`), proved on the height-filtered 2-torus embedded in $\mathbb{R}^3$.
- **Amended formalization**: `Papers.arxiv_2208_01450.birthDeathSubmoduleM_eq_N_one_torusT4_of_lt`
  proves the literal equality for all $t_4 < t < \infty$, while
  `Papers.arxiv_2208_01450.repairedBirthDeathSubmoduleN` and
  `Papers.arxiv_2208_01450.offDiagPersistentBarcode` (in `TorusExample.lean`) establish the exact
  finite barcode sets `offDiagPersistentBarcode_torusHeightPersistence_zero`,
  `offDiagPersistentBarcode_torusHeightPersistence_one`, and
  `offDiagPersistentBarcode_torusHeightPersistence_two`.

## Source & Attribution

- **Title**: *Sequents, barcodes, and homology*
- **Author(s)**: Saugata Basu, Negin Karisani, Laxmi Parida
- **Copyright**: Copyright © 2022 Saugata Basu, Negin Karisani, Laxmi Parida (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.01450 (`arXiv:2208.01450v1`); arXiv math.AT (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2208_01450` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or unproved
assumptions:

- **Section 2**: Propositional sequents $\Gamma \vdash \Delta$ over finite
  causal and effect variable sets $V_A, V_S$, componentwise inclusion partial order, equivalence
  with Boolean algebra entailment ($\bigvee_{a \in \Gamma} \neg a \vee \bigvee_{x \in \Delta} x$),
  minimal elements and barcodes of $[0, 1]$-indexed poset filtrations, measurable data maps on
  probability spaces $(X, m)$ with $m(X) = 1$, fuzzy set inclusions $S \subset_t T$, Filtration I
  $\mathcal{F}'([[\cdot]])$ and Filtration II $\mathcal{F}''([[\cdot]])$, the complete five-point
  worked example of Section 2.3, and the Lipschitz stability theory of Section 2.4 for
  $\varepsilon$-granular data maps on $\mathcal{F}_\delta([[\cdot]])$ (Lemma 2.1 and Theorem 5).
- **Section 3**: Order complexes $\Delta(P)$ (including the 6-element
  octahedron example and cone-vanishing of naive order-complex filtrations with a persistent maximum
  element), based simplicial reduced suspension $\Sigma(X, x_0)$, iterated chain suspension and the
  simplicial set $\widetilde{\Delta}(P)$, canonical identification $(\widetilde{\Delta}(P))_0 \simeq
  P$ and barycentric subdivision, minimal-element circle retractions, and the embedding of poset
  barcodes into the rational persistent homology barcodes of $\widetilde{\Delta}(\mathcal{F})$
  (Theorem 7).
- **Section 4**: Empirical cancer-genomics case study applying
  Filtration II and random forest regression to external DepMap 21Q4 CRISPR gene-dependency and
  mutation datasets (894 cell lines); this experimental section states no formal mathematical
  definitions or theorems and is outside the formalization scope.
- **Appendix A**: Finite abstract simplicial complexes, ordered
  simplicial chain groups, alternating boundary maps with $\partial_p \circ \partial_{p + 1} = 0$,
  simplicial homology $Z_p(K) / B_p(K)$, persistent homology groups $\mathrm{H}_p^{s, t}$, birth
  and death predicates, subquotients $P_p^{s, t} = M_p^{s, t} / N_p^{s, t}$ and $P_p^{s, \infty}$,
  persistent multiplicities $\mu_p^{s, t}$ and barcodes $\mathcal{B}_p(\mathcal{F})$, and the full
  worked example (Example A.1) computing the persistent singular homology over $\mathbb{Q}$
  of a 2-torus embedded vertically in $\mathbb{R}^3$ across all five height regimes.

Minor statement and formula discrepancies noted during formalization (each accompanied by a
compiling counterexample on genuine mathematical carriers and a sharp amended theorem) are
documented in `## Formalization Notes`.

## Module Guide

| Module | Paper Section | Contents |
|:--- |:--- |:--- |
| `Papers.arxiv_2208_01450.Sequents` | Sections 2.0–2.3 | `Sequent`, Boolean semantics (`sequent_le_iff_forall_evalBoolAlg_le`), `PosetFiltration`, `persistenceInterval`, `posetBarcode`, `DataMap`, `fuzzySubset`, `filtrationI`, `filtrationII`, and the 5-point worked example (`exampleDataMap`). |
| `Papers.arxiv_2208_01450.Stability` | Section 2.4 | `barcodeDist`, `dataDist`, `IsGranular`, `significantSequents`, `filtrationDelta`, `sequentBirthTime`, amended Lemma 2.1 (`abs_sequentBirthTime_sub_le`), and Theorem 5 (`barcodeDist_filtrationDelta_le`). |
| `Papers.arxiv_2208_01450.PersistentHomology` | Appendix A.1–A.4 & Section 3.0 | Ordered simplicial homology (`SimplicialChain`, `simplicialBoundary`, `simplicialHomologyLinearEquivQuotient`), `bornAt`, `diesAt`, `birthDeathSubmoduleM`, `birthDeathSubmoduleN`, `persistentSubquotient`, `persistentMultiplicity`, `persistentBarcode`, `OctahedronPoset`, and nerve cone-vanishing. |
| `Papers.arxiv_2208_01450.PosetSuspension` | Section 3 | Subdivided interval `BaryInterval`, based simplicial reduced suspension `reducedSuspensionSSet`, `suspPlus`, equator nullhomotopy `suspPlusEquatorHomotopy`, and simplicial circle `suspCircle` homology. |
| `Papers.arxiv_2208_01450.SuspendedOrderComplex` | Section 3 | Top-down chain suspension `suspendedChainFunctor`, colimit simplicial set `suspendedOrderComplexPoset`, $0$-simplex bijection `suspendedOrderComplexPoset_zero_equiv`, barycentric subdivision `suspendedOrderComplexSubdivision`, and `suspendedFiltrationFunctor`. |
| `Papers.arxiv_2208_01450.MinimalRetraction` | Section 3 | Minimal-element retraction `minimalElementRetraction`, splitting of `{p, p₀}`, two-element circle isomorphism `pairPosetOrderComplexIsoSuspCircle`, and homology vanishing under chain prepending (`chainPrepend_homologyMap_succ_eq_zero`). |
| `Papers.arxiv_2208_01450.BarcodeEmbedding` | Section 3 | Main barcode embedding theorems (`persistentMultiplicity_suspendedFiltration_pos_of_Ico`, `persistentMultiplicity_suspendedFiltration_top_pos_of_Icc`, `exists_persistentBarcode_of_mem_posetBarcode`), sequent-filtration benchmark (`sequentCubeFiltration`), and Section 3 counterexamples. |
| `Papers.arxiv_2208_01450.TorusSublevels` | Appendix A (Example A.1) | Vertical 2-torus embedding `torusEmbeddingR3` in $\mathbb{R}^3$, height function `torusHeight`, sublevel functor `torusHeightPersistence`, and homotopy/homology across all five height regimes (`t < -3`, `-3 ≤ t < -1`, `-1 ≤ t < 1`, `1 ≤ t < 3`, `3 ≤ t`). |
| `Papers.arxiv_2208_01450.TorusExample` | Appendix A (Example A.1) | Meridian/longitude $\mathrm{H}_1$ persistence basis, birth-death subquotients, diagonal discrepancy counterexamples, `repairedBirthDeathSubmoduleN`, and exact rational persistent barcodes in degrees $0, 1, 2, p + 3$ (`offDiagPersistentBarcode_torusHeightPersistence_*`). |
