# Formalization of `arXiv:2208.13062` — *Determinantal Conditions for Modules of Generalized Splines*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Title**: *Determinantal Conditions for Modules of Generalized Splines*
- **Authors**: Kariane Calta and Lauren L. Rose
- **Source**: [https://arxiv.org/abs/2208.13062](https://arxiv.org/abs/2208.13062) (`arXiv:2208.13062v1`)
- **Umbrella module**: `Papers.arxiv_2208_13062` (`Papers/arxiv_2208_13062.lean`)

## Formalization Notes

Paper: Kariane Calta and Lauren L. Rose, *"Determinantal Conditions for Modules of Generalized
Splines"*, [arXiv:2208.13062](https://arxiv.org/abs/2208.13062) (`arXiv:2208.13062v1`; *Journal of
Algebra and Its Applications*, DOI: `10.1142/s0219498824502360`).

---

### 1. Statement Discrepancy in Theorem 5.1 (Non-Noetherian Bézout Domains)

### Source Location (`arXiv:2208.13062v1`, Section 5, `main.tex` lines 736–744)

* **Statement (`main.tex`, line 736):**
  > **Theorem 5.1.** Let $R$ be a GCD domain that is not a PID. Then there always exists a spline
  > module that does not have a flow-up class basis.
* **Proof step (`main.tex`, lines 741–743):**
  > Suppose that $a, b, c$ are pairwise relatively prime, where $\langle b, c \rangle$ is not
  > principal and $a \notin \langle b, c \rangle$.

### Mathematical Explanation

In a commutative integral domain $R$, every Bézout domain (a domain in which every finitely
generated ideal is principal) is a GCD domain, whereas a Bézout domain is a principal ideal domain
if and only if it is Noetherian. When $R$ is a non-Noetherian Bézout domain — for example, a
valuation domain of non-discrete rank $1$ such as the Hahn series valuation subring
$V = \{ f \in \mathbb{Q}(\!(\mathbb{R})\!) : \mathrm{ord}(f) \ge 0 \}$ — $R$ is a GCD domain that
is not a PID, yet every two-generated ideal $\langle b, c \rangle$ is principal. Moreover, because
every Bézout domain is coherent, for any finite graph $G$ on $n$ vertices and any assignment of
nonzero edge labels $A : E(G) \to R \setminus \{0\}$, the generalized spline module $R_{(G, A)}$ is
finitely generated and each leading-term ideal $L(\mathcal{F}_i)$ is a finitely generated ideal of
$R$, hence principal; by the minimal-element argument of Theorem 3.3, $R_{(G, A)}$ always admits a
flow-up class basis.

Conversely, if $R$ is a GCD domain that is *not* a Bézout domain, then there exist nonzero elements
$b_0, c_0 \in R$ whose two-generated ideal $\langle b_0, c_0 \rangle$ is not principal; dividing out
a greatest common divisor produces nonzero relatively prime elements $b, c \in R$ with
$1 \notin \langle b, c \rangle$, and the $3$-cycle $C_3$ with pairwise relatively prime nonzero edge
labels $(1, b, c)$ yields a free generalized spline module with no flow-up class basis. Thus, over a
GCD domain $R$, every generalized spline module with nonzero edge labels admits a flow-up class
basis if and only if $R$ is a Bézout domain; under the additional hypothesis that $R$ is Noetherian
(or a unique factorization domain with ascending chain condition on principal ideals, where Bézout
implies PID), Theorem 5.1 holds as stated.

### Machine-Checked Counterexample and Amended Statements

Formalized inside `namespace Papers.arxiv_2208_13062` in `Papers/arxiv_2208_13062/FlowUpBasis.lean`
and `Papers/arxiv_2208_13062/NoFlowUpBasis.lean` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

* **Positive flow-up basis theorem for Bézout domains**
  (`hasFlowUpBasis_splineModule_of_isBezout` in `FlowUpBasis.lean`): proves that over any Bézout
  integral domain $R$, every finite simple graph $G$ on `Fin n` with nonzero edge labels $A$ has a
  flow-up class basis.
* **Counterexample to literal Theorem 5.1 and standing-hypothesis non-vacuity witness**
  (`erratum_thm5_1_counterexample` and `erratum_thm5_1_witness` in `NoFlowUpBasis.lean`):
  instantiates $R = \mathrm{HahnSeries.nonnegSubring}\;\mathbb{R}\;\mathbb{Q}$, proves simultaneously
  that $R$ is a commutative integral domain with `IsGCDMonoid R` and `¬ IsPrincipalIdealRing R`,
  while for every $n \in \mathbb{N}$, every graph $G$ on `Fin n`, and every nonzero labeling
  $A : G.\mathrm{edgeSet} \to R$, `HasFlowUpBasis (splineModule G A)` holds, and exhibits an
  explicit connected $3$-cycle witness with nonzero non-unit edge labels $(t, t^2, t^3)$.
* **Sharp repaired characterizations** (`NoFlowUpBasis.lean`):
  - `not_hasFlowUpBasis_cycleThree_of_not_mem_span`: proves the $3$-cycle non-existence argument
    whenever $a, b, c \in R \setminus \{0\}$ are pairwise relatively prime with
    $a \notin \langle b, c \rangle$.
  - `exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout`: proves that over every
    non-Bézout GCD domain $R$, there exist nonzero pairwise relatively prime labels $(a, b, c)$ on
    the connected $3$-cycle $C_3$ such that $R_{(C_3, A)}$ is free of rank $3$ yet has no flow-up
    class basis.
  - `isBezout_iff_forall_hasFlowUpBasis_splineModule` and
    `isBezout_iff_forall_connected_hasFlowUpBasis_splineModule`: prove the exact equivalence
    between `IsBezout R` and universal existence of flow-up class bases for nonzero-labeled finite
    (and connected) graphs over a GCD domain $R$.
  - `exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`: proves Theorem 5.1 for
    every Noetherian GCD domain $R$ that is not a PID.

---

### 2. Statement Discrepancy in the Section 5 Tree Remark (Zero-Divisor Labels and Vertex Ordering)

### Source Location (`arXiv:2208.13062v1`, Section 5, `main.tex` line 761)

* **Remark (`main.tex`, line 761):**
  > A trivial example would be if $G$ is a tree, since in this case $R_G$ has a flow-up class basis
  > over any commutative ring with unity. (\cite{julia}.)

### Mathematical Explanation

Under the paper's strict partition definition of flow-up classes $\mathcal{F}_i$ (Definition 2.3),
two hypotheses left implicit in the remark are necessary:

1. **Non-zero-divisor edge labels**: Over a commutative ring with zero divisors, a tree spline
   module need not admit a flow-up class basis (or even be free). For instance, on the $2$-vertex
   tree $K_2$ over $R = \mathbb{Z}/4\mathbb{Z}$ with nonzero edge label $a = 2$, every element
   $(0, f_2) \in \mathcal{F}_1$ satisfies $2 \mid f_2$, hence $2 \cdot (0, f_2) = (0, 0)$ with
   $2 \ne 0$ in $\mathbb{Z}/4\mathbb{Z}$, violating linear independence (and the spline module has
   cardinality $8$, which is not a power of $4$).
2. **Rooted-tree (parent) vertex ordering**: Even over an integral domain with nonzero edge labels,
   a tree need not have a flow-up class basis with respect to an arbitrary fixed vertex ordering.
   For example, on the $3$-vertex path $0 - 2 - 1$ ordered as $(0, 1, 2)$ over $\mathbb{Q}[x, y]$
   with edge labels $x$ on $\{0, 2\}$ and $y$ on $\{2, 1\}$, an element $(0, f_1, f_2)$ lies in the
   spline module if and only if $x \mid f_2$ and $y \mid f_1 - f_2$, so the leading-term ideal
   $L(\mathcal{F}_1) = \langle x, y \rangle$ is not principal and no flow-up class basis exists in
   that vertex ordering. Reordering the vertices so that every vertex after the root has a unique
   earlier neighbor (possible for every finite nonempty tree) restores existence of a flow-up class
   basis over any nontrivial commutative ring whenever all edge labels are non-zero-divisors.

### Machine-Checked Counterexamples and Amended Statements

Formalized inside `namespace Papers.arxiv_2208_13062` in `Papers/arxiv_2208_13062/TreeSplines.lean`
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Counterexample over $\mathbb{Z}/4\mathbb{Z}$** (`not_hasFlowUpBasis_zmod4_tree`): proves that
  $K_2$ (`⊤ : SimpleGraph (Fin 2)`) is a tree (`SimpleGraph.IsTree`), edge label
  $2 \in \mathbb{Z}/4\mathbb{Z}$ is nonzero, yet its spline module has no flow-up class basis.
* **Fixed-ordering counterexample over $\mathbb{Q}[x, y]$**
  (`not_hasFlowUpBasis_pathThree_nonparentOrder`): proves that the $3$-vertex path $0 - 2 - 1$ is a
  tree (`SimpleGraph.IsTree`) with nonzero edge labels $x, y \in \mathbb{Q}[x, y]$, yet has no
  flow-up class basis in the vertex ordering $(0, 1, 2)$.
* **Sharp amended statements and positive witness**:
  - `hasFlowUpBasis_splineModule_of_parentOrder`: over any nontrivial commutative ring $R$
    (`[CommRing R] [Nontrivial R]`), every graph on `Fin n` in parent order
    (`∀ i > 0, ∃! j < i, G.Adj j i`) with non-zero-divisor edge labels
    (`∀ e, A e ∈ nonZeroDivisors R`) admits a flow-up class basis.
  - `exists_equiv_parentOrder_of_isTree` and `exists_equiv_hasFlowUpBasis_splineModule_of_isTree`:
    every finite nonempty tree `G.IsTree` admits a vertex bijection `e : Fin (Fintype.card V) ≃ V`
    into parent order, and its relabeled spline module admits a flow-up class basis over any
    nontrivial commutative ring whenever all edge labels are non-zero-divisors.
  - `witness_tree_parentOrder`: exhibits the positive parent-ordered $3$-vertex tree $0 - 1 - 2$
    over $\mathbb{Q}[x, y]$ with edge labels $(x, y)$.

---

### 3. Minor Presentation Clarifications

* **Remark 2.2(2) (`main.tex`, line 366):** The text writes "module over $\mathbb{Z}$" for a
  general commutative ring $R$; `splineModule` in `Papers/arxiv_2208_13062/Defs.lean` formalizes the
  full $R$-module structure.
* **Example 2.6 (`main.tex`, lines 412–420):** The text assigns edge label $a_3 = 1$ while Figure 2
  displays $a_3 = 2$; the vertex labeling $(3, 15, 5)$ is an integer spline for both labelings
  (`example2_6_spline_mem_text` and `example2_6_spline_mem_figure` in
  `Papers/arxiv_2208_13062/Defs.lean`).
* **Lemma 2 (`main.tex`, lines 443–449):** The text defines $L(\mathcal{F}_i)$ as the set of
  leading terms of $\mathcal{F}_i$ without explicitly adjoining $0$, yet treats $0$ as an element of
  $L(\mathcal{F}_i)$ in the proof that $L(\mathcal{F}_i)$ is an ideal; `leadingTermIdeal` in
  `Papers/arxiv_2208_13062/Defs.lean` explicitly includes $0$ via `nestedFlowUpSubmodule`.

## Source & Attribution

- **Title**: *Determinantal Conditions for Modules of Generalized Splines*
- **Author(s)**: Kariane Calta and Lauren L. Rose
- **Source**: [https://arxiv.org/abs/2208.13062](https://arxiv.org/abs/2208.13062) (formalized version: [`arXiv:2208.13062v1`](https://arxiv.org/abs/2208.13062v1)); DOI: [10.1142/s0219498824502360](https://doi.org/10.1142/s0219498824502360); Journal reference: *Journal of Algebra and Its Applications* (2023/2024)
- **Copyright**: Copyright © 2022–2023 Kariane Calta and Lauren L. Rose (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 without warranties of any kind, subject to the disclaimer of warranties and limitation of liability in Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2208_13062.lean` and `Papers/arxiv_2208_13062/*.lean`) and accompanying `README.md` files are an AI-generated Lean 4 formalization adapted from the source preprint: mathematical definitions, lemmas, propositions, theorems, corollaries, and examples were translated into Lean 4 declarations with machine-checked proofs (with formalization notes and statement discrepancies documented in [Formalization Notes](#formalization-notes)). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Scope & Foundation

This directory provides a `sorry`-free formalization of the generalized-spline theory in
`arXiv:2208.13062v1` in Lean under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), using zero custom or megatheorem axioms and zero open-conjecture hypotheses. All
declarations are isolated inside `namespace Papers.arxiv_2208_13062`:

- Every generalized-spline definition, remark, lemma, proposition, theorem, corollary, and concrete
  example established in Sections 1–5 of `main.tex` (`arXiv:2208.13062v1`, compiled body lines
  270–849) is formalized on `Mathlib`, `TauCeti`, and `PaperLib` algebraic and graph-theoretic
  structures (`SimpleGraph`, `SimpleGraph.IsTree`, `Submodule`, `Ideal`, `Matrix`,
  `IsPrincipalIdealRing`, `IsBezout`, `IsGCDMonoid`, `MvPolynomial`, `Module.IsBasisFamily`,
  `TauCeti.IsCoherentRing`, and `HahnSeries.nonnegSubring`).
- Proposition 5.2 (freeness and non-existence of a flow-up class basis for $C_3$ with edge labels
  $(x^2, y^2, (x + y)^2)$ over $k[x, y]$, $\mathrm{char}(k) \ne 2$) is proved self-containedly by
  exhibiting an explicit $3$-element spline basis of determinant $2 x^2 y^2 (x + y)^2$ and applying
  Theorem 4.9.
- **Out-of-scope background and qualitative items**:
  1. Theorem 1.1 (the cited Section 1 theorem of Rose [1996], `main.tex`, line 337) on modules
     $M_r$ of $r$-differentiable multivariate polynomial splines over a polyhedral subdivision
     $D \subset \mathbb{R}^d$ is external geometric motivation whose objects $M_r$ and $D$ are not
     defined in `main.tex` and is not formalized here.
  2. The unnumbered qualitative Section 4 conjecture (`main.tex`, line 720) and accompanying
     literature remark (Remark 4.10, `main.tex`, line 722) refer to candidate leading terms
     $l_1, \dots, l_n$ only qualitatively by analogy with Rose–Suzuki without a closed-form formula
     in `main.tex`; no theorem in the paper depends on it.
- Routine standing conventions left implicit in the informal text — specifically, nonzero edge
  labels $A(e) \ne 0$ where needed for nonemptiness of every flow-up class $\mathcal{F}_i$ (Lemma
  1, Theorem 3.3) and non-vanishing of the determinantal divisor $Q$ (Theorems 4.4 and 4.9), and
  adjoining $0$ to the leading-term set $L(\mathcal{F}_i)$ so it forms an ideal (Lemma 2) — are
  made explicit in the Lean signatures. Two statement discrepancies in Section 5 (Theorem 5.1 on
  non-Noetherian Bézout GCD domains, and the tree remark at line 761 on zero-divisor labels and
  vertex ordering) are documented in [Formalization Notes](#formalization-notes) with compiling Lean counterexamples,
  non-vacuity witnesses, and sharp amended statements.

## Build

```bash
lake build
```

## Module Layout

| File | Scope |
|:--- |:--- |
| [`Papers/arxiv_2208_13062.lean`](Papers/arxiv_2208_13062/) | Top-level paper umbrella re-exporting all submodules |
| [`Papers/arxiv_2208_13062/Defs.lean`](Papers/arxiv_2208_13062/Defs.lean) | Generalized spline modules, edge-label products, flow-up classes and partition, leading-term ideals, minimal elements, family matrices/determinants, and $C_3$ examples (Section 2, Definitions 3.1/3.2/4.1, Lemma 2) |
| [`Papers/arxiv_2208_13062/FlowUpBasis.lean`](Papers/arxiv_2208_13062/FlowUpBasis.lean) | Nonemptiness of flow-up classes, unordered-set basis equivalence, leading-term reduction, flow-up class bases and freeness over PIDs and Bézout domains, and empty-class generalizations (Section 3) |
| [`Papers/arxiv_2208_13062/Determinants.lean`](Papers/arxiv_2208_13062/Determinants.lean) | Change-of-basis determinant characterization, PID flow-up product corollary, Cramer containment, sufficient determinantal criterion, GCD-domain lemmas, $\mathrm{lcm}$ divisibility, and pairwise-coprime determinantal basis and freeness characterizations (Section 4) |
| [`Papers/arxiv_2208_13062/NoFlowUpBasis.lean`](Papers/arxiv_2208_13062/NoFlowUpBasis.lean) | $3$-cycle obstruction, exact Bézout characterizations (arbitrary and connected graphs), amended Theorem 5.1, `HahnSeries.nonnegSubring ℝ ℚ` counterexample, and non-vacuity witness (Section 5, Theorem 5.1) |
| [`Papers/arxiv_2208_13062/PolynomialExamples.lean`](Papers/arxiv_2208_13062/PolynomialExamples.lean) | Self-contained explicit-basis proof of Proposition 5.2, Example 5.3 over $k[x, y]$, and intended-domain witnesses (Section 5) |
| [`Papers/arxiv_2208_13062/TreeSplines.lean`](Papers/arxiv_2208_13062/TreeSplines.lean) | Rooted-tree parent-order flow-up class bases, tree permutation theorem, positive tree witness, and counterexamples for zero-divisor labels and non-parent orderings (Section 5 tree remark) |

## Paper-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2208_13062`:

| Paper Item (`arXiv:2208.13062v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Thm. 1.1 (cited Rose [1996] geometric $C^r$ spline theorem, line 337) | *(out of scope)* | Cited external background on polyhedral subdivisions $D \subset \mathbb{R}^d$ and $M_r$ (not defined in `main.tex`). |
| Sec. 1, Thm. 1.2 (main GCD-domain theorem, line 341) & Sec. 4, Thm. 4.9 (line 697) | `Determinants.lean` | `isBasisFamily_splineModule_iff_exists_unit_mul_edgeLabelProd`, `moduleFree_splineModule_of_exists_det_eq_unit_mul_edgeLabelProd`, `moduleFree_splineModule_iff_exists_det_eq_unit_mul_edgeLabelProd` |
| Sec. 2, Def. 2.1 (line 357) & Rem. 2.2 (line 363) | `Defs.lean`, `FlowUpBasis.lean` | `splineModule`, `mem_splineModule_iff`, `mem_splineModule_iff_mem_span_singleton`, `zero_mem_splineModule`, `one_mem_splineModule`, `moduleFree_splineModule_of_isPrincipalIdealRing`, `exists_basis_splineModule_of_isPrincipalIdealRing` |
| Sec. 2, Def. 2.3 (line 374) & Rem. 2.4 (line 383) | `Defs.lean`, `FlowUpBasis.lean` | `flowUpClass`, `zeroFlowUpClass`, `IsFlowUpBasis`, `HasFlowUpBasis`, `hasFlowUpBasis_iff_exists_set`, `existsUnique_flowUpClass_of_ne_zero`, `mem_flowUpClass_or_zero`, `nestedFlowUpSubmodule` |
| Sec. 2, Ex. 2.5 (line 391) & Ex. 2.6 (line 412) | `Defs.lean` | `cycleThree`, `cycleThreeLabel`, `mem_splineModule_cycleThree_iff`, `example2_6_spline_mem_text`, `example2_6_spline_mem_figure` |
| Sec. 3, Lemma 1 (line 428) | `FlowUpBasis.lean` | `zeroFlowUpClass_splineModule_nonempty`, `flowUpClass_splineModule_nonempty` |
| Sec. 3, Def. 3.1, Lemma 2, Def. 3.2 & uniqueness remark (lines 439–456) | `Defs.lean` | `leadingTermIdeal`, `mem_leadingTermIdeal_iff_eq_zero_or_exists_mem_flowUpClass`, `IsMinimalFlowUp`, `IsMinimalFlowUp.associated_leadingTerm` |
| Sec. 3, Lemma 3 (line 460) | `FlowUpBasis.lean` | `exists_sub_smul_mem_higher_flowUpClass` |
| Sec. 3, Thm. 3.3 (line 469) & Remark (line 479) | `FlowUpBasis.lean` | `isFlowUpBasis_of_isMinimalFlowUp`, `isFlowUpBasis_splineModule_of_isMinimalFlowUp`, `hasFlowUpBasis_splineModule_of_isPrincipalIdealRing`, `exists_generalFlowUpBasis_of_isPrincipal`, `exists_generalFlowUpBasis_of_isPrincipalIdealRing`, `hasFlowUpBasis_splineModule_of_isBezout` |
| Sec. 4, Def. 4.1 (line 488) | `Defs.lean` | `ofFamily`, `familyMatrix`, `familyDet`, `familyDet_eq_prod_of_mem_flowUpClass` |
| Sec. 4, Thm. 4.2 (line 493) | `Determinants.lean` | `isBasisFamily_iff_exists_unit_mul_familyDet`, `isBasisFamily_iff_associated_familyDet`, `familyDet_ne_zero_of_isBasisFamily` |
| Sec. 4, Cor. 4.3 (line 506) | `Determinants.lean` | `isBasisFamily_iff_exists_unit_mul_prod_leadingTerm`, `isBasisFamily_splineModule_iff_exists_unit_mul_prod_leadingTerm` |
| Sec. 4, Lemma 4 (line 520) | `Determinants.lean` | `smul_mem_span_of_familyDet_eq`, `familyDet_smul_mem_span`, `familyDet_smul_mem_span_self` |
| Sec. 4, Thm. 4.4 (line 561) | `Determinants.lean` | `isBasisFamily_of_dvd_familyDet`, `isBasisFamily_splineModule_of_dvd_familyDet`, `isBasisFamily_splineModule_of_dvd_familyDet_of_ne_zero` |
| Sec. 4, Lemmas 5, 6, 7 (lines 617–635) | `Determinants.lean` | `associated_gcd_mul_right`, `dvd_mul_iff_dvd_mul_gcd`, `dvd_of_dvd_mul_left_of_isRelPrime`, `pairwise_isRelPrime_pow` |
| Sec. 4, Thm. 4.7 (line 638) | `Determinants.lean` | `edgeLabel_dvd_familyDet`, `lcm_edgeLabel_dvd_familyDet`, `exists_lcm_edgeLabel_dvd_familyDet`, `associated_lcm_edgeLabelProd`, `prod_edgeLabel_dvd_familyDet` |
| Sec. 4, Prop. 4.8 (line 658) | `Determinants.lean` | `familyDet_dvd_of_isBasisFamily` |
| Sec. 4, Lemma 8 (line 680) | `Determinants.lean` | `isUnit_of_dvd_prod_erase` |
| Sec. 5, Thm. 5.1 (line 736; see [Formalization Notes](#formalization-notes) §1) | `NoFlowUpBasis.lean` | `not_hasFlowUpBasis_cycleThree_of_not_mem_span`, `exists_cycleThree_free_and_not_hasFlowUpBasis_of_not_isBezout`, `isBezout_iff_forall_hasFlowUpBasis_splineModule`, `isBezout_iff_forall_connected_hasFlowUpBasis_splineModule`, `exists_cycleThree_not_hasFlowUpBasis_of_isNoetherianRing_not_pid`, `erratum_thm5_1_counterexample`, `erratum_thm5_1_witness` |
| Sec. 5, Prop. 5.2 (line 753) | `PolynomialExamples.lean` | `prop52Label`, `prop52BasisFamily`, `familyDet_prop52BasisFamily`, `isBasisFamily_prop52BasisFamily`, `moduleFree_prop52`, `not_hasFlowUpBasis_prop52`, `prop5_2_free_and_not_hasFlowUpBasis` |
| Sec. 5, Tree remark (line 761; see [Formalization Notes](#formalization-notes) §2) | `TreeSplines.lean` | `hasFlowUpBasis_splineModule_of_parentOrder`, `exists_equiv_parentOrder_of_isTree`, `exists_equiv_hasFlowUpBasis_splineModule_of_isTree`, `witness_tree_parentOrder`, `not_hasFlowUpBasis_zmod4_tree`, `not_hasFlowUpBasis_pathThree_nonparentOrder` |
| Sec. 5, Ex. 5.3 (line 769) | `PolynomialExamples.lean` | `example53Label`, `example53BasisFamily`, `example53BasisFamily_def`, `familyDet_example53BasisFamily`, `example5_3_isFlowUpBasis`, `example5_3_hasFlowUpBasis`, `witness_thm4_14_gcd_cycleThree` |
