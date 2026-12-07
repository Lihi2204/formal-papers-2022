# Autohomeomorphisms of the Finite Powers of the Double Arrow (`arXiv:2208.00509v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 (`v4.36.0`, `module` system) formalization of **Sebastián Barría** and **Carlos Martínez-Ranero**, *"Autohomeomorphisms of the finite powers of the double arrow"*, `arXiv:2208.00509v1` (`main.tex`, 513 compiled lines).

## Formalization Notes

All line references below refer to `main.tex` (`arXiv:2208.00509v1`).

### 1. Strict `d < 1` Endpoint Condition in Section 4 (`main.tex` lines 328, 338–340)

- **Original statement**: *"A Sorgenfrey rectangle denote any set of the form $[a,b[\times [c,d[$ where $a,b,c,d\in [0,1[$; $a<b$ and $c<d$."* (`main.tex` line 328), followed by `Proposition 4.1` clauses `(1)` ($\bigcup \mathcal{T} = \Delta_2 \setminus \Delta$) and `(3)` (vertical fiber $\{x\} \times (x, 1)$ covered by $\{T_m : m \ge 1\}$ with $T_k$ lying strictly above $T_{k+1}$).
- **Issue**: If every $T = [a, b) \times [c, d) \in \mathcal{T}$ had $d < 1$, then at $x = 0$ the top rectangle $T_1 = [a_1, b_1) \times [c_1, d_1)$ meeting $\{0\} \times (0, 1)$ has $d_1 < 1$, so $(0, d_1) \in (\{0\} \times (0, 1)) \setminus T_1$ must lie in some $T_k$ with $k \ge 2$, contradicting the top-to-bottom ordering of `(3)` ($T_k$ lying strictly below $T_1$, hence below $c_1 < d_1$). By contrast, allowing upper endpoints $b, d \le 1$ (so $T_1$ has $d_1 = 1$, matching Bennett–Burke–Lutzer 2012 while keeping $a, c \in [0, 1)$ and $T^S = [c, d) \times [a, b)$ valid on $[0, 1)_{\mathbb{S}}^2$ since `SorgenfreyRect` allows $b, d \le 1$) makes `Proposition 4.1` true.
- **Formalization repair**: `SorgenfreyRect` requires `hb1 : b ≤ 1` and `hd1 : d ≤ 1` (still disjoint from $\{1\} \times \mathbb{R}$ and $\mathbb{R} \times \{1\}$ as half-open $[a, b) \times [c, d) \subseteq [0, 1)_{\mathbb{S}}^2$, so `SorgenfreyRect.reflect` $T^S = [c, d) \times [a, b)$ remains a valid `SorgenfreyRect`), `proposition_4_1_rectangle_partition` is proved in full, and `proposition_4_1_strict_lt_one_counterexample` formalizes the impossibility under the literal strict bound `∀ n, (T n).d < 1`.

### 2. Implicit Non-Degeneracy Hypotheses (`1 ≤ m`, `V.Nonempty`)

- **Positive dimension `1 ≤ m`** (`Theorem 1.5` / `Theorem 2.7`, `Proposition 3.1`, `Lemma 3.3`): `main.tex` tacitly assumes $m \ge 1$ when writing $h^0 \times \cdots \times h^{m-1}$, $a \in {}^{m-1}\mathbb{A}$, and $\sigma = \sigma_{m-1}$ (`lines 117–119, 199–201`), $\rho(x) = \{x(0), \dots, x(m-1)\}$ (`lines 241, 246–249`), and $x_0 < x_1 < \dots < x_{m-1}$ (`lines 278–283`). For $m = 0$, ${}^0\mathbb{A}$ is a singleton (so it admits no pairwise disjoint infinite sequence of nonempty boxes), whereas $\mathcal{F}_0(\mathbb{A}) = \emptyset$ (so $\Delta_0(\mathbb{A})/\!\sim \not\simeq_t \mathcal{F}_0(\mathbb{A})$ and $\mathcal{F}_0(\mathbb{A})$ is vacuously homogeneous yet not homeomorphic to ${}^0\mathbb{A}$). Accordingly, `theorem_2_6_autohomeo_decomposition`, `proposition_3_1_ganea_doubleArrow`, and `lemma_3_3_homeomorph_of_homogeneous` explicitly assume `(hm : 1 ≤ m)`.
- **Nonempty clopen set `V.Nonempty`** (`Proposition 3.2`, `lines 251–254`): `main.tex` states *"Every clopen subset of ${}^m\mathbb{A}$ is homeomorphic to ${}^m\mathbb{A}$."* Since $\emptyset$ is clopen in ${}^m\mathbb{A}$ and cannot be homeomorphic to the nonempty space ${}^m\mathbb{A}$, `proposition_3_2_clopen_homeomorph` explicitly takes the tacit non-emptiness hypothesis `(hne : V.Nonempty)`.

## Source & Attribution

- **Title**: *Autohomeomorphisms of the finite powers of the double arrow*
- **Author(s)**: Sebastian Barria, Carlos Martinez-Ranero
- **Copyright**: Copyright © 2022 Sebastian Barria, Carlos Martinez-Ranero (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.00509 (`arXiv:2208.00509v1`); arXiv math.GN (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) (https://creativecommons.org/licenses/by/4.0/, legalcode: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind, in accordance with Section 5 of the CC BY 4.0 Public License (see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

All declarations live inside `namespace Papers.arxiv_2208_00509` and are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms:

- [`Defs.lean`](Papers/arxiv_2208_00509/Defs.lean):
  - `isTopologicallyHomogeneous_of_continuousAdd`, `IsCountableDenseHomogeneous`: topological homogeneity of commutative paratopological groups using `TopologicalSpace.IsTopologicallyHomogeneous` (imported from `PaperLib.Topology.Homeomorph.Homogeneous`) and countable dense homogeneity predicate (`Section 1`, `Section 2`).
  - `DoubleArrow`: Alexandroff's double arrow space $\mathbb{A} = ((0, 1] \times \{0\}) \cup ([0, 1) \times \{1\})$, realized as the closed order-convex interval $[\langle 0, 1\rangle, \langle 1, 0\rangle]$ inside `TopologicalSpace.SplitInterval`, together with its order topology, compactness, Hausdorff, first-countability, separability, basic clopen intervals `DoubleArrow.clopenInterval`, and interval homeomorphisms `DoubleArrow.homeomorphClopenInterval`.
  - `IsGoodOn`, `IsGood`, `isGoodOn_iff_line`: $j_0$-good and good subsets for maps $\mathbb{A} \to {}^m\mathbb{A}$ (`Definition 2.3`, `Remark 2.4`).
- [`OrderedSimplex.lean`](Papers/arxiv_2208_00509/OrderedSimplex.lean):
  - `OrderedSimplex`, `orderedSimplexToFiniteSubsets`: the ordered $m$-simplex $\Delta_m(X) = \{x \in {}^m X : \forall i \le j,\, x(i) \le x(j)\}$ and the canonical surjection $\rho : \Delta_m(X) \to \mathcal{F}_m(X)$ onto `TopologicalSpace.FiniteSubsets X m`.
  - `ganeaHomeomorphOfCompactT2`: Ganea's quotient homeomorphism $\Delta_m(X)/\!\sim \;\simeq_t \mathcal{F}_m(X)$ (`Proposition 3.1`).
  - `ganeaHomeomorphTwo`: direct homeomorphism $\Delta_2(X) \simeq_t \mathcal{F}_2(X)$ for order-closed linearly ordered spaces (`Corollary 4.6`).
- [`SorgenfreyInterval.lean`](Papers/arxiv_2208_00509/SorgenfreyInterval.lean):
  - `SorgenfreyUnitInterval`, `sorgenfreyUnitIntervalHomeomorph`: the Sorgenfrey half-open unit interval $[0, 1)_{\mathbb{S}} \subseteq \mathbb{S}$ (`TopologicalSpace.SorgenfreyLine`) and an explicit piecewise-affine homeomorphism $[0, 1)_{\mathbb{S}} \simeq_t \mathbb{S}$ (`Section 4`).
- [`ClopenBoxHelpers.lean`](Papers/arxiv_2208_00509/ClopenBoxHelpers.lean):
  - `ClopenSeg`, `ClopenBox`, `clopen_ordConnected_eq_clopenInterval`, `factor_images_clopenInterval`: clopen interval/box algebra in ${}^m\mathbb{A}$ and order-convexity characterization of clopen subsets of $\mathbb{A}$.
- [`DoubleArrowMonotone.lean`](Papers/arxiv_2208_00509/DoubleArrowMonotone.lean):
  - `proposition_2_1_local_monotone`: every continuous $h : \mathbb{A} \to \mathbb{A}$ is monotone or antitone on each member of a pairwise disjoint sequence of clopen intervals with dense union (`Proposition 2.1`, citing Hernández-Gutiérrez 2013 Prop. 3.1).
  - `proposition_2_2_local_strict_monotone`: every continuous monotone/antitone $h : \mathbb{A} \to \mathbb{A}$ is either constant or strictly monotone/antitone on some nonempty clopen interval (`Proposition 2.2`).
- [`DoubleArrowAutohomeo.lean`](Papers/arxiv_2208_00509/DoubleArrowAutohomeo.lean):
  - `claim_2_5_not_isGδ_of_two_injective`, `lemma_2_5_exists_good_sequence`: embeddings $h : \mathbb{A} \to {}^m\mathbb{A}$ with $G_\delta$ range admit a pairwise disjoint sequence of good clopen intervals with dense union (`Lemma 2.5`, `Claim 2.6`).
- [`DoubleArrowGoodBox.lean`](Papers/arxiv_2208_00509/DoubleArrowGoodBox.lean):
  - `claim_2_6_good_on_box`: Baire-category inductive extraction of a nonempty clopen sub-box on which an autohomeomorphism of ${}^m\mathbb{A}$ restricts to a coordinate permutation composed with a product of strictly monotone or strictly antitone homeomorphisms onto clopen intervals (`Claim 2.8` in `Theorem 2.7`).
- [`DoubleArrowBoxDecomp.lean`](Papers/arxiv_2208_00509/DoubleArrowBoxDecomp.lean):
  - `theorem_2_6_autohomeo_decomposition`: every autohomeomorphism of ${}^m\mathbb{A}$ ($m \ge 1$) restricts on each member of a pairwise disjoint dense sequence of basic clopen boxes to a product of strictly monotone or strictly antitone homeomorphisms ($I_n^j \simeq_t J_n^j$) onto clopen intervals composed with a coordinate permutation (`Theorem 1.5` / `Theorem 2.7`).
- [`DoubleArrowCDH.lean`](Papers/arxiv_2208_00509/DoubleArrowCDH.lean):
  - `corollary_2_7_not_countableDenseHomogeneous`: ${}^m\mathbb{A}$ is not countable dense homogeneous for any $m \ge 1$ (`Corollary 2.9`).
- [`SymmetricProductDoubleArrow.lean`](Papers/arxiv_2208_00509/SymmetricProductDoubleArrow.lean):
  - `proposition_3_1_ganea_doubleArrow`: $\Delta_m(\mathbb{A})/\!\sim \;\simeq_t \mathcal{F}_m(\mathbb{A})$ for $m \ge 1$ (`Proposition 3.1`).
  - `proposition_3_2_clopen_homeomorph`: every nonempty clopen subset of ${}^m\mathbb{A}$ is homeomorphic to ${}^m\mathbb{A}$ (`Proposition 3.2`).
  - `lemma_3_3_homeomorph_of_homogeneous`: if $\mathcal{F}_m(\mathbb{A})$ ($m \ge 1$) is homogeneous, then $\mathcal{F}_m(\mathbb{A}) \simeq_t {}^m\mathbb{A}$ (`Lemma 3.3`).
  - `claim_3_4_countable_fiber_jump`, `theorem_3_4_not_homogeneous`: $\mathcal{F}_m(\mathbb{A})$ is not homogeneous for any $m \ge 2$ (`Theorem 1.3` / `Theorem 3.4`, `Claim 3.5`).
- [`SorgenfreySymmetricProduct.lean`](Papers/arxiv_2208_00509/SorgenfreySymmetricProduct.lean):
  - `SorgenfreyRect`, `proposition_4_1_rectangle_partition`, `proposition_4_1_strict_lt_one_counterexample`: countable pairwise disjoint Sorgenfrey-rectangle partition of $\Delta_2([0, 1)_{\mathbb{S}}) \setminus \Delta$ bounded away from the diagonal and trapped between consecutive lines $L_k, L_{k+2}$, plus the strict $d < 1$ counterexample (`Proposition 4.1`, after Bennett–Burke–Lutzer 2012).
  - `theorem_4_3_delta2_homeomorph_sorgenfrey_sq`: $\Delta_2(\mathbb{S}) \simeq_t \mathbb{S}^2$ (`Theorem 4.3`, `Claim 4.4`, `Claim 4.5`).
  - `corollary_4_4_F2_sorgenfrey_homeomorph`, `corollary_4_4_F2_sorgenfrey_homogeneous`: $\mathcal{F}_2(\mathbb{S}) \simeq_t \mathbb{S}^2$ and $\mathcal{F}_2(\mathbb{S})$ is homogeneous (`Theorem 1.4` / `Corollary 4.6`).

## Source Correspondence Table

| Paper Result (`main.tex`) | Lean 4 Declaration (`Papers.arxiv_2208_00509`) |
|---|---|
| Definition of homogeneous (`line 88`) | `TopologicalSpace.IsTopologicallyHomogeneous`, `isTopologicallyHomogeneous_of_continuousAdd` |
| Theorem 1.3 / Theorem 3.4 (`lines 103–105, 286–288`) | `theorem_3_4_not_homogeneous` |
| Theorem 1.4 / Corollary 4.6 (`lines 111–113, 395–397`) | `corollary_4_4_F2_sorgenfrey_homeomorph`, `corollary_4_4_F2_sorgenfrey_homogeneous` |
| Theorem 1.5 / Theorem 2.7 (`lines 117–119, 199–201`) | `theorem_2_6_autohomeo_decomposition` |
| Double arrow space $\mathbb{A}$ (`lines 140–143`) | `DoubleArrow`, `DoubleArrow.mkLeft`, `DoubleArrow.mkRight`, `DoubleArrow.pi` |
| Proposition 2.1 (`lines 147–149`) | `proposition_2_1_local_monotone` |
| Proposition 2.2 (`lines 151–153`) | `proposition_2_2_local_strict_monotone` |
| Definition 2.3 & Remark 2.4 (`lines 157–164`) | `IsGoodOn`, `IsGood`, `isGoodOn_iff_line` |
| Lemma 2.5 & Claim 2.6 (`lines 169–178`) | `claim_2_5_not_isGδ_of_two_injective`, `lemma_2_5_exists_good_sequence` |
| Claim 2.8 (in Theorem 2.7) (`lines 215–219`) | `claim_2_6_good_on_box` |
| Corollary 2.9 (`lines 231–234`) | `corollary_2_7_not_countableDenseHomogeneous` |
| Proposition 3.1 (`lines 246–249`) | `ganeaHomeomorphOfCompactT2`, `proposition_3_1_ganea_doubleArrow` |
| Proposition 3.2 (`lines 251–254`) | `proposition_3_2_clopen_homeomorph` |
| Lemma 3.3 (`lines 278–281`) | `lemma_3_3_homeomorph_of_homogeneous` |
| Claim 3.5 (in Theorem 3.4) (`lines 292–294`) | `claim_3_4_countable_fiber_jump` |
| Sorgenfrey rectangle & Proposition 4.1 (`lines 328–343`) | `SorgenfreyRect`, `proposition_4_1_rectangle_partition`, `proposition_4_1_strict_lt_one_counterexample` |
| Theorem 4.3 & Claims 4.4–4.5 (`lines 352–393`) | `theorem_4_3_delta2_homeomorph_sorgenfrey_sq` |

## Proof-Notation Notes

The source file `main.tex` also contains several tacit conventions and minor typographic/indexing slips whose mathematical intent is clear in context (formalized cleanly without alteration to the results):

- **Implicit `1 ≤ m` and `V.Nonempty`** (`lines 117–119, 199–201, 241, 246–254, 278–283`): detailed in `## Formalization Notes` §2 above.
- **Claim 2.6 (`lines 177, 184–185`)**: alternates between $j_0, j_1$ and $i_0, i_1$ (`h_{i_1}`, `x(i_0)`, `I_{N,i}^{j_0}`) for the same pair of distinct coordinates.
- **Theorem 2.7 (`lines 209–212, 223, 227`)**: writes `I^j_i`/`\sigma(i)` (`line 209`), `I^{k-1}_i`/`j_{x,0}` (`line 212`), `h_i` (`line 223`), and `h^0 \times \dots \times h^m` (`line 227`) for `I^{j-1}_i`, `\sigma_j(i)`, `I^{k-1}_k`, `j_{x,k}`, `h_j`, and `h^0 \times \dots \times h^{m-1}`.
- **Theorem 3.4 & Claim 3.5 (`lines 291–301`)**: introduces $j_0 \ne j_1$ then writes $\alpha_{i_0}, \alpha_{i_1}$; writes `\alpha_{i_k}(\langle a, 0\rangle) < \pi(\alpha_{i_0}(\langle a, 1\rangle))` for $\pi(\alpha_{i_k}(\langle a, 0\rangle)) < \pi(\alpha_{i_k}(\langle a, 1\rangle))$; and writes `\langle \pi(\alpha_{i_1}(\langle a, 0\rangle)), 1\rangle` in $Q_a^-$ for $\langle \pi(\alpha_{i_1}(\langle a, 1\rangle)), 0\rangle$.
- **Theorem 4.3 (`lines 377, 390`)**: writes `y < y_n` (`line 377`) for $x < y_n$ near $(x, x) \in \Delta$, and defines $\tilde{L}_k$ (`line 390`) from $(1/k, 0)$ to $(1, 1)$ for $k \ge 1$ (vertical at $k = 1$, non-vertical for $k \ge 2$, which suffices for $1/k < \varepsilon/2$ when $\varepsilon \le 2$ and is indexed as `k + 2` in `lineLower`).
