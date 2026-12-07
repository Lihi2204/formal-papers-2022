# On certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **M. M. Zubairu, A. Umar, and J. A. Aliyu**, *On certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`, 2022). Every definition, lemma, theorem, corollary, example, and remark in Sections 1–5 of `main.tex` is formalized in `namespace Papers.arxiv_2204_07427` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or unproved hypotheses.

## Formalization Notes

The notes below record compiled statement discrepancies and proof-level adaptations in M. M. Zubairu, A. Umar, and J. A. Aliyu, *On certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain* (`arXiv:2204.07427v1`, `main.tex`), together with genuine-carrier counterexamples and the statements proved in `namespace Papers.arxiv_2204_07427` under standard Lean axioms.

---

### 1. Left vs. Right Abundance and Adequacy Terminology (Section 3, Lemma 10 & Remark 11; Section 4, Theorem 15)

- **Compiled source locations (`arXiv:2204.07427v1`)**:
  - Section 3 definition (`main.tex`, line 143):
    > *"A semigroup $S$ is said to be **right abundant** (resp., **left abundant**) if each $\mathcal{L}^*$-class (resp., each $\mathcal{R}^*$-class) contains an idempotent, and is abundant if each $\mathcal{L}^*$-class and $\mathcal{R}^*$-class of $S$ contains an idempotent."*
  - Lemma 10 (`main.tex`, lines 220–227): *"The semigroup $\mathcal{ODCT}_n$ is left abundant."*
  - Remark 11 (`main.tex`, lines 230–243): *"In contrast with [Umar–Zubairu (arXiv:1804.10057), Lemma 1.20], the semigroup $\mathcal{ODCT}_n$ is not right abundant for $n \ge 3$ ... However, the semigroup $\mathcal{ODCT}_n$ is right abundant for $1 \le n \le 2$."*
  - Theorem 15 (`main.tex`, lines 299–300): *"Let $\mathcal{ODCT}_n$ be as defined in Eq. (3). Then $\mathcal{ODCT}_n$ is left adequate."*
- **Note**:
  Line 143 defines *right abundant* by requiring an idempotent in each $\mathcal{L}^*$-class (`IsRightAbundant`) and *left abundant* by requiring an idempotent in each $\mathcal{R}^*$-class (`IsLeftAbundant`). However, Lemma 10's proof constructs the upper-truncation idempotent $\epsilon = \binom{1\; 2\; \ldots\; \{p,\ldots,n\}}{1\; 2\; \ldots\; p} \in L^*_\alpha$ in every $\mathcal{L}^*$-class of $\mathcal{ODCT}_n$, which establishes *right abundance* under line 143's definition, whereas Remark 11 exhibits $\alpha = \binom{\{1,2\}\; 3}{1\; 2} \in \mathcal{ODCT}_3$ whose singleton $\mathcal{R}^*$-class $R^*_\alpha = \{\alpha\}$ contains no idempotent, giving a counterexample to *left abundance* (and hence *left adequacy*) under line 143's definition for all $n \ge 3$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2204_07427.not_exists_idempotent_mem_greenRStarClass_remark11Map` (`StarredGreen.lean`): for `remark11Map : ODCT 3` ($\alpha = [1, 1, 2]$), `greenRStarClass remark11Map = {remark11Map}` contains no idempotent.
  - `Papers.arxiv_2204_07427.not_isLeftAbundant_odct_of_three_le` (`StarredGreen.lean`): for all $n \ge 3$, `¬ IsLeftAbundant (ODCT n)`.
  - `Papers.arxiv_2204_07427.not_isLeftAdequate_odct_of_three_le` (`Rank.lean`): for all $n \ge 3$, `¬ IsLeftAdequate (ODCT n)`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2204_07427.odct_exists_idempotent_mem_greenLStarClass` and `Papers.arxiv_2204_07427.isRightAbundant_odct` (`StarredGreen.lean`): every $\mathcal{L}^*$-class of `ODCT n` contains an idempotent (`IsRightAbundant (ODCT n)` holds for all $n$).
  - `Papers.arxiv_2204_07427.isLeftAbundant_odct_iff_le_two` and `Papers.arxiv_2204_07427.isAbundant_odct_iff_le_two` (`StarredGreen.lean`): `IsLeftAbundant (ODCT n) ↔ n ≤ 2` and `IsAbundant (ODCT n) ↔ n ≤ 2`.
  - `Papers.arxiv_2204_07427.isRightAdequate_odct`, `Papers.arxiv_2204_07427.isLeftAdequate_odct_iff_le_two`, and `Papers.arxiv_2204_07427.isAdequate_odct_iff_le_two` (`Rank.lean`): `IsRightAdequate (ODCT n)` holds for all $n$, while `IsLeftAdequate (ODCT n) ↔ n ≤ 2` and `IsAdequate (ODCT n) ↔ n ≤ 2`.

---

### 2. Quantifier and Boundary-Rank Range in Corollary 30 (Section 5)

- **Compiled source location (`arXiv:2204.07427v1`)**:
  - Corollary 30 (`main.tex`, lines 591–600):
    > *"Let $\alpha, \beta \in \mathcal{ODCT}_n$ be such that $\alpha = \binom{A_1\; \ldots\; A_p}{1\; \ldots\; p}$, $(1 \le p \le n)$. Then $\alpha \le \beta$ if and only if (i) $(\max A_1)\beta = 1$ and $(\min A_p)\beta = p$; and (ii) $(i)\beta^{-1} = A_i$ for some $i \in \{2, 3, \ldots, p - 1\}$."*
- **Note**:
  1. Condition (ii) writes *"for some $i \in \{2, 3, \ldots, p - 1\}$"* instead of *"for all $i \in \{2, 3, \ldots, p - 1\}$"* (compare Theorem 26(ii), `main.tex` line 462, from which Corollary 30 is deduced). When $p \ge 4$, matching a single interior fiber $(i)\beta^{-1} = A_i$ does not suffice to ensure $\alpha \le \beta$.
  2. Writing $(1 \le p \le n)$ overlaps the rank-$1$ and rank-$2$ cases treated separately in Corollaries 28 and 29: at $p = 1$, $\alpha = \binom{[n]}{1}$ satisfies $\alpha \le \beta$ for every $\beta \in \mathcal{ODCT}_n$ even when $(\max A_1)\beta = n\beta > 1$; and at $p \in \{1, 2\}$, the index set $\{2, \ldots, p - 1\}$ is empty, so an existential condition over $i \in \{2, \ldots, p - 1\}$ does not hold even for $\alpha \le \alpha$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2204_07427.corollary30_some_quantifier_counterexample_fin5` (`NaturalOrder.lean`): on `ODCT 5` at rank $p = 4$ ($3 \le p \le 5$), `corollary30CounterAlpha` ($[1, 2, 3, 3, 4]$, blocks $\{1\}, \{2\}, \{3, 4\}, \{5\}$) and `corollary30CounterBeta` ($[1, 2, 3, 4, 4]$, blocks $\{1\}, \{2\}, \{3\}, \{4, 5\}$) satisfy $(\max A_1)\beta = 1$, $(\min A_4)\beta = 4$, and $(2)\beta^{-1} = \{2\} = A_2$, yet $\alpha \nleq \beta$ because $(3)\beta^{-1} = \{3\} \ne \{3, 4\} = A_3$.
  - `Papers.arxiv_2204_07427.corollary30_rank_one_boundary_counterexample_fin2` (`NaturalOrder.lean`): on `ODCT 2`, `MitschLE (odctBot _) 1` holds at $p = 1$ while `(odctEval 1 (max A₁) : ℕ) = 2 ≠ 1`, and at $p \in \{1, 2\}$ the existential condition over $i \in \{2, \ldots, p - 1\}$ fails for `MitschLE 1 1`.
- **Amended statements in Lean**:
  - `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm_three_le` (`NaturalOrder.lean`): for $3 \le p \le n$, `MitschLE α β` holds iff $(\max A_1)\beta = 1$, $(\min A_p)\beta = p$, and `∀ i ∈ Set.Icc 2 (p - 1), odctPreimageNat β i = A i`.
  - `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm_two_le` (`NaturalOrder.lean`): uniform characterization across $2 \le p \le n$.
  - `Papers.arxiv_2204_07427.odct_mitschLE_iff_of_hasODCTBlockForm` (`NaturalOrder.lean`): complete characterization across all $1 \le p \le n$ (`p = 1 ∨ (2 ≤ p ∧ ...)`).

---

### 3. Proof-Level Adaptation in Lemma 17 (Section 4)

- **Compiled source location (`arXiv:2204.07427v1`)**:
  - Lemma 17 (`main.tex`, lines 318–331): *"For $1 \le p \le n - 2$, $G_p \subseteq \langle G_{p+1} \rangle$."*
- **Note**:
  The statement holds as written. The paper's proof splits the top kernel block $A_p$ into two nonempty parts $A_p' \cup A_p''$, which requires $|A_p| \ge 2$ and does not apply when $A_p = \{n\}$ is a singleton while an earlier block has size at least $2$. In `Papers.arxiv_2204_07427.odctG_subset_closure_succ` (`Rank.lean`), the lemma is proved directly for all $\alpha \in G_p$ by splitting at an adjacent equal pair $\alpha(m + 1) = \alpha(m)$ (which always exists since $p \le n - 2 < n$).

## Source & Attribution

- **Title**: *On certain Semigroup of Order-decreasing Full Contraction Mappings of a Finite Chain*
- **Author(s)**: M. M. Zubairu, A. Umar, J. A. Aliyu
- **Copyright**: Copyright © 2022 M. M. Zubairu, A. Umar, J. A. Aliyu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.07427 (`arXiv:2204.07427v1`); arXiv math.GR (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2204_07427.lean` and `Papers/arxiv_2204_07427/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2204.07427v1`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

Let $[n] = \{1, 2, \ldots, n\}$ (`Chain n := Set.Icc 1 n`) with diagram-order composition `(x)(α * β) = ((x)α)β` (`Semigroup.EndRight (Chain n)`). The paper studies the contraction transformation monoids

$$\mathcal{ODCT}_n \le \mathcal{OCT}_n \le \mathcal{ORCT}_n \le \mathcal{CT}_n \le \mathcal{T}_n \hookrightarrow \mathcal{P}_n,$$

establishing Green's and starred Green's equivalences, abundance and adequacy properties, the semilattice of idempotents $E(\mathcal{ODCT}_n)$, the exact semigroup ranks of $K_{n-1} = \mathcal{ODCT}_n \setminus \{\mathrm{id}_{[n]}\}$ and $\mathcal{ODCT}_n$, and characterizations of Mitsch's natural partial order on $\mathcal{OCT}_n$ and $\mathcal{ODCT}_n$. Cited background lemmas (Fountain 1982 on $J^*(a)$, Umar–Zubairu 2021 on $E(\mathcal{ORCT}_n)$, Doyen 1984 on unique minimum generating sets of finite $\mathcal{J}$-trivial semigroups, and Marques-Smith–Sullivan 2003 on Mitsch's natural partial order in $\mathcal{P}_n$) are all proved directly in Lean under standard Lean axioms.

| Module | Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2204_07427/Defs.lean` | Sections 1 & 2 | `Chain`, `PartialTrans`, `FullTrans`, `CT`, `OCT`, `ORCT`, `ODCT`, `catalanSubmonoid`, `IsTransversal`, `IsConvexKernelPartition`, `HasOCTBlockForm`, `HasODCTBlockForm`, `odct_exists_hasODCTBlockForm`, `odctIm_eq_of_odctRank_eq`, `odct_eq_of_ker_eq`, `isJTrivial_odct`, `odct_green_relations_eq`, `odct_isRegularElem_iff_isIdempotentElem` |
| `Papers/arxiv_2204_07427/StarredGreen.lean` | Section 3 | `GreenLStar`, `GreenLStarOver`, `greenLStar_iff_greenLStarOver`, `GreenHStar`, `GreenDStar`, `jStarIdeal`, `GreenJStar`, `mem_jStarIdeal_iff_exists_dStar_chain`, `odct_greenLStar_iff_im_eq`, `odct_greenRStar_iff_eq`, `odct_greenHStar_eq_greenRStar`, `odct_greenDStar_eq_greenLStar`, `odct_greenDStar_eq_greenJStar`, `isRightAbundant_odct`, `remark11Map`, `not_isLeftAbundant_odct_of_three_le`, `isLeftAbundant_odct_iff_le_two` |
| `Papers/arxiv_2204_07427/Rank.lean` | Section 4 | `semigroupRank`, `IsMinimalGeneratingSet`, `IsMinimumGeneratingFinset`, `orct_isIdempotentElem_iff_exists_clamp`, `odct_isIdempotentElem_iff_exists_odctCap`, `isSemilatticeSemigroup_odctIdempotents`, `isRightAdequate_odct`, `not_isLeftAdequate_odct_of_three_le`, `exists_unique_minimalGeneratingSet`, `isMinimumGeneratingFinset_of_isMinimalGeneratingSet`, `odctG_subset_closure_succ`, `odctG_subset_closure_sub_one`, `natCard_odctG_sub_one`, `semigroupRank_odctKSubsemigroup_sub_one`, `semigroupRank_odct` |
| `Papers/arxiv_2204_07427/NaturalOrder.lean` | Section 5 | `MitschLE`, `mitschLE_isPartialOrder`, `partialTrans_mitschLE_iff`, `oct_preimage_subset_of_relCompInv_subset`, `oct_mitschLE_const_iff`, `oct_mitschLE_iff_of_hasOCTBlockForm_two`, `oct_mitschLE_iff_of_hasOCTBlockForm`, `example27_alpha_le_beta1`, `example27_not_alpha_le_beta2`, `odctBot_mitschLE`, `odct_mitschLE_iff_of_hasODCTBlockForm_two`, `odct_mitschLE_iff_of_hasODCTBlockForm_three_le`, `odct_mitschLE_iff_of_hasODCTBlockForm` |
| `Papers/arxiv_2204_07427.lean` | Umbrella | Re-exports `Defs`, `StarredGreen`, `Rank`, and `NaturalOrder` |
