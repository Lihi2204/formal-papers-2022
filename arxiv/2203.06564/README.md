# Ternary Rings of Operators Arising from Inverse Semigroups (`arXiv:2203.06564`)

Complete Lean 4 formalization of Robert Pluta and Bernard Russo, *"Ternary rings of operators
arising from inverse semigroups"* (`arXiv:2203.06564`). All theorems are proved in namespace
`Papers.arxiv_2203_06564` with zero `sorry`s and depend strictly on standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Ternary rings of operators arising from inverse semigroups*
- **Author(s)**: Robert Pluta, Bernard Russo
- **Copyright**: Copyright © 2022 Robert Pluta, Bernard Russo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.06564 (`arXiv:2203.06564`); arXiv math.OA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Completeness**: Formalizes all compiled definitions, examples, remarks, lemmas, propositions,
  theorems, and corollaries of Sections 1–4 of `arXiv:2203.06564` on canonical shared carriers
  (`Semigroup.ExtendedBicyclic`, `Semigroup.Semiheap`, `Semigroup.Subsemiheap`,
  `InverseSemigroup`, `OperatorSpace.ConcreteTRO`, `OperatorSpace.ConcreteWStarTRO`,
  `Submodule.IsInjectiveOpSpace`, and `InverseSemigroup.leftRegularRep` / `vonNeumannAlgebra` /
  `generatedWStarTRO` on `lp (fun _ : E ↦ ℂ) 2`).
- **Errata**: Seven mathematical discrepancies in the compiled source preprint (including the
  occurrence of diagonal-free Case 3.3.1 subsemiheaps in Proposition 3.12 / Theorem 3.19 and the
  unboundedness of $\Phi_0$ in Proposition 4.1) are documented in
  [Formalization Notes](#formalization-notes), each backed by a compiling counterexample and a proved sharp repair. In
  particular, Corollary 4.3 (`cor:0211221`) is proved unconditionally for all subsemiheaps of $E$
  via exact block-multiplicity $W^*$-TRO realizations.

## Module Overview

| Module | Paper Section | Key Results |
| --- | --- | --- |
| [`Papers/arxiv_2203_06564.lean`](Papers/arxiv_2203_06564/) | Umbrella | Re-exports all paper modules |
| [`Basic.lean`](Papers/arxiv_2203_06564/Basic.lean) | Section 1 | Semiheaps (Def. 1.1), inverse semigroups (Rem. 1.2), symmetric inverse semigroup & Wagner–Preston (Ex. 1.3), extended bicyclic semigroup $E$, shift realization on $\ell^2(\mathbb{Z})$, idempotent cuts (Ex. 1.4, Erratum 1) |
| [`DiagramsExamples.lean`](Papers/arxiv_2203_06564/DiagramsExamples.lean) | Section 2 | Four-case triple product (Lem. 2.1), two-point propagation rules (Lem. 2.2–2.3, Diagrams 1–10), subsemiheap families (Ex. 2.4–2.7, Errata 2–3), involution/translation symmetries & bicyclic subsemigroup separation (Rem. 2.8) |
| [`QuadrantCases.lean`](Papers/arxiv_2203_06564/QuadrantCases.lean) | Section 3 (Part 1) | Global four-case partition, Remark 3.1 quadrant-cut reduction (Erratum 4), Case (1) 27-subcase scheme, Case 1.1.1 (Lem. 3.2), Case 1.1.2 (Prop. 3.3) |
| [`SubcaseElimination.lean`](Papers/arxiv_2203_06564/SubcaseElimination.lean) | Section 3 (Part 2) | Elimination of Cases 1.2–3.2 (Lem. 3.7–3.11), Proposition 3.12 & complete Case 3.3.1 shifted-periodic classification (Erratum 5), Case 3.3.3 minimal shifts and 13-subcase elimination (Lem. 3.13) |
| [`Case113Periodic.lean`](Papers/arxiv_2203_06564/Case113Periodic.lean) | Section 3 (Part 2A) | Right-null and ample rows, Lemmas 3.5–3.6, Proposition 3.4 classifying Case 1.1.3 |
| [`Case333Classification.lean`](Papers/arxiv_2203_06564/Case333Classification.lean) | Section 3 (Part 3) | Case 3.3.3 subcase (12) structure (Lem. 3.14), classification of subcases (12)–(13) (Prop. 3.15–3.16, Erratum 6), elimination of subcases (1)–(2) (Lem. 3.17), Proposition 3.18 |
| [`Classification.lean`](Papers/arxiv_2203_06564/Classification.lean) | Section 3 (Part 4) | Repaired Theorem 3.19 (`thm_quadrant_classification`, `thm_inductive_limit_classification`), Erratum 5 counterexample (`thm319_not_directed_union_of_six_families`), and complete explicit global classification (`thm_global_explicit_classification`) |
| [`RegularRepCounterexamples.lean`](Papers/arxiv_2203_06564/RegularRepCounterexamples.lean) | Section 4 (Part 1) | Left regular representation $\pi_E$, Proposition 4.1 counterexamples (`prop41_not_contractive_counterexample`, `prop41_unbounded_counterexample`, Erratum 7), Example 4.2 completely contractive idempotent-cut compressions, block-multiplicity realization and injectivity of $\mathrm{VN}(E)$ |
| [`Injectivity.lean`](Papers/arxiv_2203_06564/Injectivity.lean) | Section 4 (Part 2) | Corollary 4.3 (`cor43_isInjectiveOpSpace_generatedWStarTRO`): unconditional injectivity of $\mathrm{VNTRO}(K)$ for every subsemiheap $K \le E$ via exact block-multiplicity realizations |

## Supporting `PaperLib` Modules

Reusable, paper-independent infrastructure added for this formalization:

- `PaperLib.GroupTheory.Semigroup.ExtendedBicyclic` — the extended bicyclic inverse semigroup $E = \mathbb{Z} \times \mathbb{Z}$, idempotents, translations, $E$-unitary property, and trivial maximal subgroups.
- `PaperLib.GroupTheory.Semigroup.Semiheap` — semiheaps, subsemiheaps, anti-equivalences, inverse-semigroup semiheap structure, and one-/two-sided idempotent cuts.
- `PaperLib.Analysis.OperatorSpace.TernaryRingExt` — concrete TROs, concrete $W^*$-TROs, WOT closure, left-right complete contractions, and injectivity permanence under contractive projections and unitary equivalence.
- `PaperLib.Analysis.OperatorSpace.BlockMultiplicityTRO` — block-multiplicity $W^*$-TROs $\bigoplus_\gamma (\mathcal{B}(\ell^2(C_\gamma), \ell^2(R_\gamma)) \otimes I_{M_\gamma})$, block matrix units, explicit completely contractive projections, and injectivity.
- `PaperLib.Analysis.OperatorSpace.InverseSemigroupRep` — left regular representation $\pi$ on $\ell^2(S)$, linear independence of $\pi(S)$, reduced $C^*$-algebra $C^*_{\mathrm{red}}(S)$, von Neumann algebra $\mathrm{VN}(S)$, and generated TRO / $W^*$-TRO for subsemiheaps.

## Formalization Notes

Source: Robert Pluta and Bernard Russo, *"Ternary rings of operators arising from inverse
semigroups"*, `arXiv:2203.06564` (`main.tex`, submitted 2022-03-12).

Each entry below documents a statement or displayed formula in the compiled source that is
mathematically false under the paper's standing assumptions, together with its verified Lean 4
counterexample and sharp repaired theorem in `Papers.arxiv_2203_06564`.

---

### 1. Section 1.3 idempotent-sandwich display (`main.tex:279`)

- **Source statement**: In the four-case display for $a_{i, i} a_{p, q} a_{j, j}$ in $E$, the
  second branch ($p \le i$ and $j \ge q + i - p$) is printed as $a_{j - q + p,\, q}$.
- **Mathematical discrepancy**: For $p \le i$ and $j \ge q + i - p$, one has
  $a_{i, i} a_{p, q} = a_{i, q + i - p}$ and
  $a_{i, q + i - p} a_{j, j} = a_{i + j - (q + i - p),\, j} = a_{j - q + p,\, j}$, not
  $a_{j - q + p,\, q}$.
- **Verified counterexample**: For $i = 1$, $p = 0$, $q = 0$, $j = 2$,
  $a_{1, 1} a_{0, 0} a_{2, 2} = a_{2, 2} \ne a_{2, 0}$
  (`Basic.lean`: `idem_sandwich_line279_counterexample`).
- **Repaired statement**: `Basic.lean`: `idem_mul_a_mul_idem_eq_cases`.

---

### 2. Example 2.6 strict index chain (`ex:1201211`, `main.tex:807`)

- **Source statement**: For $K = \{a_{\alpha_0, \beta_0}\} \cup
  \{a_{\alpha_0 + k_j, \beta_0 + k_j} : j = 1, \dots, \ell_0 - 1\} \cup
  K_{\alpha_0 + k_{\ell_0}, \beta_0 + k_{\ell_0}}^\sigma$, the hypotheses require
  $0 < k_1 < \cdots < k_{\ell_0 - 1}$ and $k_{\ell_0} > 0$, omitting the condition
  $k_{\ell_0 - 1} < k_{\ell_0}$.
- **Mathematical discrepancy**: Without $k_{\ell_0 - 1} < k_{\ell_0}$, diagonal elements
  $a_{\alpha_0 + k_j, \beta_0 + k_j}$ with $k_j > k_{\ell_0}$ can interact via the triple product
  with $K_{\alpha_0 + k_{\ell_0}, \beta_0 + k_{\ell_0}}^\sigma$ to produce elements outside $K$.
- **Verified counterexample**: With $\alpha_0 = \beta_0 = 0$, $\ell_0 = 2$, $k_1 = 4$,
  $k_2 = 1$, and $\sigma = 2$, the set $S = \{a_{0, 0}, a_{4, 4}\} \cup K_{1, 1}^2$ contains
  $a_{4, 4}$ and $a_{1, 3}$, yet $a_{4, 4} a_{1, 3}^* a_{4, 4} = a_{6, 4} \notin S$, so $S$ is
  not closed under the triple product (`DiagramsExamples.lean`:
  `example26_missing_bound_counterexample`).
- **Repaired statement**: Requiring $k_j < k_{\ell_0}$ for all $j = 1, \dots, \ell_0 - 1$ yields a
  genuine subsemiheap (`DiagramsExamples.lean`: `diagPlusGridSubsemiheap`,
  `diagPlusPeriodicSubsemiheap`).

---

### 3. Example 2.7 inverse-subsemigroup claim (`example:1220211`, `main.tex:888`)

- **Source statement**: For arbitrary $\alpha_0, \beta_0 \in \mathbb{Z}$, $p > 0$, and
  $A \subseteq \{0, 1, \dots, p - 1\}$, Example 2.7 states that
  $K = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ is a sub-inverse semigroup of $E$.
- **Mathematical discrepancy**: $K$ is always a subsemiheap of $E$, but when $A \ne \emptyset$ and
  $\alpha_0 \ne \beta_0$ it is not closed under $x \mapsto x^*$ (nor under multiplication in
  general).
- **Verified counterexample**: With $\alpha_0 = 0$, $\beta_0 = 1$, $p = 1$, and $A = \{0\}$,
  $K = K_{0, 1}^1$ contains $a_{0, 1}$ whereas $a_{0, 1}^* = a_{1, 0} \notin K$
  (`DiagramsExamples.lean`: `example27_not_inverseSubsemigroup_counterexample`).
- **Repaired statement**: $K$ is a subsemiheap for all $\alpha_0, \beta_0 \in \mathbb{Z}$
  (`periodicSubsemiheap`), and for $A \ne \emptyset$ it is an inverse subsemigroup if and only if
  $\alpha_0 = \beta_0$ (`DiagramsExamples.lean`: `isInverseSubsemigroup_periodicSubsemiheap_iff`).

---

### 4. Remark 3.1 Case (4) half-plane cuts (`rem:0308221`, `main.tex:1091, 1094`)

- **Source statement**: For a Case (4) subsemiheap $K$ (neither row-bounded nor column-bounded
  below), Remark 3.1 asserts that $K_{(\alpha)} = K \cap \{a_{i, j} : i \ge \alpha\}$ lies in
  Case (3) and $K^{(\beta)} = K \cap \{a_{i, j} : j \ge \beta\}$ lies in Case (2).
- **Mathematical discrepancy**: A Case (4) subsemiheap can have row and column coordinates coupled
  so that bounding one coordinate from below automatically bounds the other from below (or makes
  the cut empty).
- **Verified counterexample**: For the negative diagonal $K = \{a_{k, k} : k \le 0\}$, $K$ lies in
  Case (4), yet $K_{(\alpha)}$ is empty for $\alpha > 0$ and lies in Case (1) (not Case (3)) for
  $\alpha \le 0$, and symmetrically for $K^{(\beta)}$
  (`QuadrantCases.lean`: `remark31_counterexample`).
- **Repaired statement**: Every nonempty subsemiheap $K \le E$ is the monotone supremum of the
  sequence of Case (1) quadrant cuts $K \cap K_{-n, -n}$ for $n \ge N_0$
  (`QuadrantCases.lean`: `exists_monotone_isCase1_iSup_eq`).

---

### 5. Proposition 3.12 (`prop:1217211`, `main.tex:1915`) and Theorem 3.19 (`thm:0211221`, `main.tex:2823–2853`) — Case 3.3.1 occurrence

- **Source statement**: Proposition 3.12 claims that neither Case 3.3.1 nor Case 3.3.2 occurs;
  consequently Theorem 3.19 classifies all subsemiheaps of $E$ as inductive limits of six
  corner-containing Case (1) families.
- **Mathematical discrepancy**: Case 3.3.2 indeed does not occur (`not_isCase3_3_2`), and Case
  3.3.1 does not occur when $a_{\alpha_0, \beta_0} \in K$ (`not_isCase3_3_1_of_corner_mem`).
  However, diagonal-free Case 3.3.1 subsemiheaps with $a_{\alpha_0, \beta_0} \notin K$ do exist,
  and they are not directed unions (hence not monotone inductive limits) of subsemiheaps from the
  six corner-containing families.
- **Verified counterexample**: The shifted periodic subsemiheap
  $K = K_{0, 1}^2 \cup K_{1, 0}^2 = \{a_{i, j} : i, j \ge 0,\; i - j \equiv 1 \pmod 2\}$
  lies in Case 3.3.1 at $(0, 0)$ (`SubcaseElimination.lean`: `prop312_case331_counterexample`) and
  is not a directed union or monotone supremum of subsemiheaps from the six original families
  (`Classification.lean`: `thm319_not_directed_union_of_six_families`,
  `thm319_not_monotone_seq_of_six_families`).
- **Repaired statement**:
  - Exact Case 3.3.1 characterization: a subsemiheap $K$ lies in Case 3.3.1 at
    $(\alpha_0, \beta_0)$ if and only if
    $K = \bigcup_{k \in A} K_{\alpha_0 + k,\, \beta_0 + ((k + d) \bmod \sigma)}^\sigma$ for some
    $\sigma \ge 2$, $1 \le d < \sigma$, and $A \subseteq \{0, \dots, \sigma - 1\}$ with
    $0 \in A$ and $\sigma - d \in A$ (`SubcaseElimination.lean`: `case3_3_1_classification`,
    `isCase3_3_1_iff_shiftedPeriodicSubsemiheap`).
  - Adjoining this seventh family repairs the complete Case (1) classification
    (`Classification.lean`: `thm_quadrant_classification`, `thm_quadrant_classification_exact`)
    and the inductive-limit theorem (`thm_inductive_limit_classification`), and yields the complete
    explicit global classification of all subsemiheaps of $E$
    (`thm_global_explicit_classification`).

---

### 6. Propositions 3.15 (`prop:1213211`, `main.tex:2289`), 3.18 (`prop:0102221`, `main.tex:2810`), and Theorem 3.19 (`main.tex:2850`) — omitted corner grid and base shift

- **Source statement**: In Case 3.3.3 subcase (12), the printed classification formula
  $K = \bigcup_{i=0}^n K_{q_i, q_i}^p$ with $1 \le q = q_0 < q_1 < \cdots < q_n < p$ omits both
  the corner grid $K_{\alpha_0, \beta_0}^p$ (corresponding to $q = 0$) and the translation shift
  $(\alpha_0, \beta_0)$.
- **Mathematical discrepancy**: Every subsemiheap in Case 3.3.3 subcase (12) contains its corner
  $a_{\alpha_0, \beta_0}$ and the entire grid $K_{\alpha_0, \beta_0}^p$, which is disjoint from
  $\bigcup_{i=0}^n K_{\alpha_0 + q_i, \beta_0 + q_i}^p$ when $1 \le q_i < p$; additionally, when
  $(\alpha_0, \beta_0) \ne (0, 0)$, unshifted grids $K_{q_i, q_i}^p$ do not match $K$.
- **Verified counterexample**: For $K = K_{0, 0}^2 \cup K_{1, 1}^2$ (Case 3.3.3 subcase (12) with
  $\alpha_0 = \beta_0 = 0$, $p = 2$, $q = 1$), the literal formula yields only $K_{1, 1}^2$, which
  omits $a_{0, 0} \in K$
  (`Case333Classification.lean`: `prop315_missing_corner_and_shift_counterexample`).
- **Repaired statement**: $K = K_{\alpha_0, \beta_0}^p \cup \bigcup_{i=0}^n
  K_{\alpha_0 + q_i, \beta_0 + q_i}^p = \bigcup_{k \in A} K_{\alpha_0 + k, \beta_0 + k}^p$ with
  $0 \in A$ and $q \in A$ (`Case333Classification.lean`: `prop_case3_3_3_12`,
  `prop_case3_3_3_12_eq_sup_iSup`, `prop_case3_3_3`, `isCase3_3_3_iff_periodicSubsemiheap`).

---

### 7. Proposition 4.1 (`prop:0908211`, `main.tex:2925–2943`) and Example 4.2 (`exam:0916211`, `main.tex:2945–2951`)

- **Source statement**: For an inverse semigroup $S$ and a subsemiheap $K \le S$, Proposition 4.1
  asserts that the linear idempotent
  $\Phi_0\bigl(\sum_i \lambda_i \pi(x_i)\bigr) = \sum_{x_i \in K} \lambda_i \pi(x_i)$ on
  $\mathrm{span}\,\pi(S)$ is contractive, and hence extends to a contractive projection on
  $C^*_{\mathrm{red}}(S)$ and a completely contractive projection from $\mathrm{VN}(S)$ onto
  $\mathrm{VNTRO}(K)$. Example 4.2 further identifies the idempotent-cut map
  $\pi(x) \mapsto \pi(e x f)$ with $\Phi_0$ for $K = e S f$.
- **Mathematical discrepancy**:
  1. While $\Phi_0$ is well-defined and idempotent on $\mathrm{span}\,\pi(S)$ (because
     $\{\pi(x) : x \in S\}$ is linearly independent in $\mathcal{B}(\ell^2(S))$), the norm
     calculation in the proof treats the vectors $\pi(x_i)\xi$ as mutually orthogonal in
     $\ell^2(S)$, which fails whenever distinct elements $x_i, x_j \in S$ satisfy
     $x_i z = x_j w$ (for instance, for commuting idempotents $a_{0, 0}, a_{1, 1} \in E$,
     $\pi(a_{0, 0}) e_{a_{1, 0}} = \pi(a_{1, 1}) e_{a_{1, 0}} = e_{a_{1, 0}}$). Consequently
     $\Phi_0$ is in general neither contractive nor even bounded.
  2. In Example 4.2, the compression $T \mapsto \pi(e) T \pi(f)$ is indeed a completely contractive
     projection from $\mathrm{VN}(S)$ onto $\mathrm{VNTRO}(e S f)$, but it differs from $\Phi_0$
     (since $\pi(e x f) \ne 0$ even when $x \notin e S f$).
- **Verified counterexamples**:
  - Non-contractivity: on $E$ with $K = \{a_{1, 1}\}$ and
    $T = 2 \pi(a_{1, 1}) - \pi(a_{0, 0})$, $\|T\| = 1$ while $\|\Phi_0(T)\| = 2$
    (`RegularRepCounterexamples.lean`: `prop41_not_contractive_counterexample`).
  - Unboundedness: on $E$ with $K = D_{0, 0}(2\mathbb{N}) = \{a_{2n, 2n} : n \ge 0\}$, there is a
    sequence $T_N \in \mathrm{span}\,\pi(E)$ with $\|T_N\| \le 1$ and $\|\Phi_0(T_N)\| \ge N$
    for every $N \in \mathbb{N}$
    (`RegularRepCounterexamples.lean`: `prop41_unbounded_counterexample`).
  - Separation from Example 4.2: for $K = a_{1, 1} E a_{1, 1}$, the compression maps
    $\pi(a_{0, 0}) \mapsto \pi(a_{1, 1}) \ne 0$ whereas $\Phi_0(\pi(a_{0, 0})) = 0$
    (`RegularRepCounterexamples.lean`: `example42_differs_from_phi0`).
- **Repaired statements**:
  - Example 4.2 holds unconditionally via the two-sided and one-sided compressions
    $T \mapsto \pi(e) T \pi(f)$, $T \mapsto \pi(e) T$, $T \mapsto T \pi(f)$
    (`RegularRepCounterexamples.lean`: `isInjectiveOpSpace_generatedWStarTRO_idempotentCut`,
    `isInjectiveOpSpace_generatedWStarTRO_leftIdempotentCut`,
    `isInjectiveOpSpace_generatedWStarTRO_rightIdempotentCut`).
  - **Corollary 4.3 (`cor:0211221`) remains unconditionally true** for every subsemiheap $K \le E$
    (including all repaired Case 3.3.1 families), proved directly without Proposition 4.1 via the
    explicit global classification (`thm_global_explicit_classification`) and exact
    block-multiplicity $W^*$-TRO realizations (`Injectivity.lean`:
    `cor43_isInjectiveOpSpace_generatedWStarTRO`).
