# Boosting Isomorphic Model Filtering with Invariants (`arXiv:2201.10516`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of João Araújo, Choiwah Chow, and Mikoláš Janota,
*Boosting Isomorphic Model Filtering with Invariants* (`arXiv:2201.10516`).

## Source & Attribution

- **Title**: *Boosting Isomorphic Model Filtering with Invariants*
- **Author(s)**: João Araújo, Choiwah Chow, Mikoláš Janota
- **Copyright**: Copyright © 2022 João Araújo, Choiwah Chow, Mikoláš Janota (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10516 (`arXiv:2201.10516v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes all mathematical definitions, propositions, algorithms, equations, and
soundness claims from Sections 2–5 of `arXiv:2201.10516`—together with the Section 6
single-isomorphism-class comparison bound—strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section 6's empirical Mace4 benchmark timings, tables, and
scatter plots are computational experiments outside the scope of formal proof.

Relational algebras $(D, \Sigma_F, \Sigma_R)$, strong isomorphisms, and first-order formulas
are built directly on Mathlib's canonical `FirstOrder.Language`, `FirstOrder.Language.Structure`,
`FirstOrder.Language.Equiv`, and `FirstOrder.Language.Formula` APIs.

## Modules

- `Papers/arxiv_2201_10516/Preliminaries.lean` — Section 2 (`sec:mathbackground`): relational
  algebra order, Proposition 1 (`prop:solution:FOLformula`), preservation of definable sets
  (including the explicit binary-operation example), sorted invariant vectors, and the
  one-way relation-homomorphism note.
- `Papers/arxiv_2201_10516/BasicInvariants.lean` — Section 3 (`sec:basic:invariants`): all 19
  hand-crafted basic invariants (**U1–U4**, **B1–B10**, **R1–R4**, **T1**), Proposition 2
  (`prop:u3`), pointwise and sorted-vector isomorphism invariance for every basic invariant, and
  the two Section 3 algebraic remarks on group and finite-semigroup idempotents.
- `Papers/arxiv_2201_10516/RandomInvariants.lean` — Section 4 (`sec:randominvariants`):
  expression trees, executable and nondeterministic models of Algorithm 1
  (`algorithm:generate:random:invariant`), the Figure 1 / Equation (1) tree
  $x = (x * y) + x'$, semantic equivalence with Mathlib `Formula.Realize`, Proposition 3
  (`prop:random:invariant`), the quality score Equation (2) (`eq:1`) with pairwise-comparison
  and monotonicity theorems, and greedy selection Algorithm 2
  (`algorithm:select:random:invariant`).
- `Papers/arxiv_2201_10516/InvariantAlgorithm.lean` — Section 5 (`sec:algorithm`) & Section 6
  (`main.tex:608`): combined per-element and lexicographically sorted model invariant vectors,
  soundness of independent/parallel block-wise isomorphism filtering, worst-case $\binom{m}{2}$
  and single-class best-case $m - 1$ comparison counts, and Equation (3) (`eq:max:invariants`)
  counting theorems for unsorted tables and sorted model keys.
- `Papers/arxiv_2201_10516/Witnesses.lean` — Concrete non-degenerate order-3 relational algebra
  witnesses (exercising unary, binary, and ternary operations plus a binary relation) confirming
  joint satisfiability, non-isomorphism separation, and parallel block filtering.
- `Papers/arxiv_2201_10516.lean` — Root export module for `Papers.arxiv_2201_10516`.

## Main Source-to-Lean Mapping

| Source item (`main.tex`) | Lean declaration (`namespace Papers.arxiv_2201_10516`) |
| :--- | :--- |
| Section 2, definable-set preservation (`L179-191`) | `image_realizeSet_eq`, `assocPairFormula`, `image_assocPairSet_eq` |
| Proposition 1 (`prop:solution:FOLformula`, `L203-209`) | `prop_solution_FOLformula`, `realize_formula_iff_of_equiv` |
| Section 3, group & finite-semigroup idempotents (`L226-228`) | `group_card_idempotents_eq_one`, `finite_semigroup_exists_idempotent` |
| Unary invariants **U1–U4** (`L237-242`) & Proposition 2 (`prop:u3`, `L250-289`) | `invU1`–`invU4`, `u3Preimage_image_eq`, `prop_u3`, `sortedInvariantVector_invU1_eq`–`sortedInvariantVector_invU4_eq` |
| Binary operation invariants **B1–B10** (`L300-311`) | `leftPow`, `invB1`–`invB10`, `sortedInvariantVector_invB1_eq`–`sortedInvariantVector_invB10_eq` |
| Binary relation invariants **R1–R4** (`L318-323`) | `invR1`–`invR4`, `sortedInvariantVector_invR1_eq`–`sortedInvariantVector_invR4_eq` |
| Ternary operation invariant **T1** (`L328-330`) | `invT1`, `sortedInvariantVector_invT1_eq` |
| Figure 1 / Equation (1) (`eq:random:invariants`, `L350-377`) | `exampleAlgLang`, `exampleExprTree`, `exampleExprTree_depth`, `exampleExprTree_holds_iff` |
| Algorithm 1 (`algorithm:generate:random:invariant`, `L379-409`) | `ExprTerm`, `RootOp`, `ExprTree`, `IsAlg1Tree`, `buildNode`, `generateRandomInvariant`, `IsAlg1Tree.depth_le` |
| Proposition 3 (`prop:random:invariant`, `L411-423`) | `formulaSolutionCount`, `exprSolutionCount`, `prop_random_invariant`, `prop_random_invariant_generate` |
| Quality measure Equation (2) (`eq:1`, `L427-431`) | `partitionScore`, `invariantSetScore`, `partitionScore_eq_two_mul_sum_choose`, `invariantSetScore_anti` |
| Algorithm 2 (`algorithm:select:random:invariant`, `L442-469`) | `greedyStep`, `greedySelect`, `greedySelect_subset`, `greedySelect_card_le`, `greedySelect_local_optimal` |
| Section 5 combined invariant & parallel filtering (`L474-489`) | `combinedElementVector`, `combinedModelVector`, `combinedModelVector_eq_of_equiv`, `parallelFilter_sound`, `parallelFilter_models_sound` |
| Section 4 & 6 comparison counts (`L427-428, L608`) | `isoFilterWithCount`, `isoFilterWithCount_worst_case`, `isoFilterWithCount_best_case` |
| Equation (3) (`eq:max:invariants`, `L491-496`) | `card_unsortedInvariantVectors`, `card_sortedInvariantVectors`, `card_sortedInvariantVectors_le_prod_pow`, `choose_add_sub_one_lt_pow` |

## Formalization Notes

Three minor statement discrepancies in `arXiv:2201.10516` (`main.tex`) were identified during formalization; each is documented with a compiling counterexample and a sharp repaired statement proved under standard Lean axioms:

1. **Relational isomorphism condition (`main.tex:170-171`, `prop:solution:FOLformula`)**:
   The informal definition at `main.tex:170-171` states only the forward implication
   $(a_1, \dots, a_n) \in R^A \implies (f(a_1), \dots, f(a_n)) \in R^B$ for relations $R \in \Sigma_R$.
   Under this one-way condition alone, `f = id` from the order-2 empty relation structure
   `EmptyRelTwo` to the single-edge structure `DiagRelTwo` is a bijective homomorphism
   (`FirstOrder.Language.Hom`) that fails Proposition 1 (`prop:solution:FOLformula`) on the
   atomic formula $R(x, y)$ (`Papers.arxiv_2201_10516.weakRelationalIso_not_preserve_FOL`).
   As reflected by the paper's own citation of Marker Theorem 1.1.10 (`main.tex:183`) and the
   invocation that "$f^{-1}: B \to A$ is an isomorphism too" in the proof of Proposition 2
   (`main.tex:265`), requiring both $f$ and $f^{-1}$ to preserve relations recovers the standard
   bidirectional condition `FirstOrder.Language.Equiv` (`equivOfBijectiveHomAndInv`), under
   which Proposition 1 and all relation invariants (**R1–R4**) hold unconditionally.

2. **Algorithm 2 output cardinality bound (`main.tex:446`, `algorithm:select:random:invariant`)**:
   Algorithm 2's `\Output` line states $|K| < T$, whereas the loop condition
   `\While{$\neg \done \land |K| < T$}` (`main.tex:452`) performs $K \gets K \cup \{a\}$
   (`main.tex:464`) when $|K| = T - 1$. Consequently, whenever an improving invariant is found
   at $|K| = T - 1$ (for instance at $T = 1$ with two models separated by a single invariant,
   proved in `Papers.arxiv_2201_10516.greedySelect_strict_bound_counterexample`), Algorithm 2
   returns $|K| = T$, not $|K| < T$. The sharp postcondition $|K| \le T$ is proved in
   `Papers.arxiv_2201_10516.greedySelect_card_le` (together with `greedySelect_card_le_min`
   and early-termination local optimality `greedySelect_local_optimal`).

3. **Unsorted vs. lexicographically sorted invariant vectors in Equation (3) (`main.tex:482, 491-496`, `eq:max:invariants`)**:
   Equation (3) gives $\prod_{i=1}^k m_i^n$ as the maximum number of distinct invariant vectors
   for an order-$n$ algebra and $k$ invariants with value counts $m_1, \dots, m_k$, illustrated
   at `main.tex:492` by the 4 unordered-domain tuples `[0,0], [0,1], [1,0], [1,1]`. This formula
   is exact for **unsorted** per-element tables (`card_unsortedInvariantVectors`), whereas for
   the **lexicographically sorted** model invariant vectors used as hash keys in Section 5
   (`main.tex:482`), permutations such as `[0,1]` and `[1,0]` map to the same sorted key. The
   exact count of sorted keys is $\binom{\prod_{i=1}^k m_i + n - 1}{n}$
   (`card_sortedInvariantVectors`, `card_sortedInvariantMultisets`), which is always bounded
   above by $\prod_{i=1}^k m_i^n$ (`card_sortedInvariantVectors_le_prod_pow`) and strictly
   smaller whenever $n \ge 2$ and $\prod_{i=1}^k m_i \ge 2$ (`choose_add_sub_one_lt_pow`;
   explicit `3 < 4` witness at $m = 2, n = 2$ in `sortedInvariantVectors_lt_unsorted_two_two`).
   (In Equation (2) at `main.tex:429`, the summation index is clarified from $|S_j|(|S_j| - 1)$
   to $|S_i|(|S_i| - 1)$.)
