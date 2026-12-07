# Galois Theory for Analogical Classifiers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Galois theory for analogical classifiers*
- **Author(s)**: Miguel Couceiro, Erkko Lehtonen
- **Copyright**: Copyright © 2022 Miguel Couceiro, Erkko Lehtonen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.04593 (`arXiv:2205.04593v1`); arXiv cs.AI (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes `arXiv:2205.04593v1` (*Galois theory for analogical classifiers* by
Miguel Couceiro and Erkko Lehtonen) in Lean 4. Every definition, lemma, fact, proposition,
theorem, and example in the preprint is formalized and proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional
conjecture hypotheses.

### Summary of Formalized Results

1. **Galois Theories for Functions and Relational Constraints (Section 2)**:
   - Multi-argument functions $\mathcal{F}_{AB}$ (`MultiFunc`), operations $\mathcal{O}_A$
     (`MultiOp`), functional composition $CK$ (`compFunc`, `compMultiFunc`, `compSet`), projections
     $\mathcal{J}_A$ (`projOp`, `projections`), clones and generated clones $\langle F \rangle$
     (`IsClone`, `cloneGen`), the minor quasi-order $f \le g$ (`IsMinor`), minions (`IsMinion`),
     and $(C_1, C_2)$-clonoids (`IsRightStable`, `IsLeftStable`, `IsClonoid`).
   - Relational constraints $\mathcal{R}_{AB}$ (`RelConstraint`), preservation $f \triangleright (R, S)$
     (`Preserves`), the $\mathrm{Pol}$–$\mathrm{Inv}$ Galois connection (`pol`, `inv`,
     `galoisConnection_pol_inv`, `galoisConnection_polRel_invRel`), and
     $(C_1, C_2)$-constraints $\mathcal{R}_{AB}^{(C_1, C_2)}$ (`cloneConstraints`).
   - **Theorem 1** and **Theorem 3**: characterization of constraint-definable function classes as
     locally closed minions (`isDefinableByConstraints_iff_isLocallyClosed_isMinion`),
     arity-$m$-constraint-definable classes as $m$-locally closed minions
     (`isDefinableByArityConstraints_iff_isMLocallyClosed_isMinion`), and
     $(C_1, C_2)$-constraint-definable classes as locally closed $(C_1, C_2)$-clonoids
     (`isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid`).
   - **Theorem 2** and **Theorem 4**: characterization of function-definable and
     $n$-ary-function-definable sets of relational constraints (`isDefinableByFunctions_iff`,
     `isDefinableByNaryFunctions_iff`) and of definable sets of $(C_1, C_2)$-constraints
     (`isCloneConstraintDefinable_iff`) via local closure, empty and binary equality constraints,
     relaxations, and nonempty conjunctive minors.

2. **Formal Models of Analogy (Section 3)**:
   - Axiomatic postulates for quaternary analogy relations (symmetry, central permutation,
     reflexivity, identity, internal reversal, extreme permutation, external reversal, strong inner
     reflexivity, strong reflexivity, uniqueness, and Lepage's postulate bundle `IsLepageAnalogy`)
     and their logical dependencies.
   - Antić's algebraic model of analogical proportions over an arbitrary first-order signature
     (`IsTermJustification`, `justificationSet`, `IsAnticHeterogeneousProportion`,
     `anticAnalogyModel`, `algebraLanguage`, `anticAnalogies`, `boolR5_mem_anticAnalogies`) and
     proofs that every single-domain Antić analogy model satisfies internal reversal, symmetry,
     external reversal, and reflexivity (together with a concrete counterexample on `Fin 3` over a
     countably infinite variable supply showing that extreme permutation does not hold in general).
   - **Example 5**: Antić's five Boolean models of analogy
     $R_1, R_2, R_3, R_4, R_5 \subseteq \{0, 1\}^4$ (`boolR1`..`boolR5`, `boolAnalogy`) and their
     algebraic and postulate characterizations.

3. **Galois Theory for Analogical Classifiers (Section 4)**:
   - **Definition 6** and **Proposition 7** (Equation (1)): analogy-preserving functions
     $\mathsf{AP}(R, S)$ (`IsAnalogyPreserving`, `analogicalClassifiers`), the derived relation
     $S' = S \cup \{(a, b, c, d) \in B^4 \mid \neg \exists x \in B,\ (a, b, c, x) \in S\}$
     (`derivedRel`), and the equality $\mathsf{AP}(R, S) = \mathrm{Pol}(R, S')$
     (`analogicalClassifiers_eq_pol_derivedRel`).
   - **Example 8**: explicit determination of the derived Boolean relations
     $R_1', R_2', R_3', R_4', R_5'$ (`derivedRel_boolR1`..`derivedRel_boolR5`).
   - **Theorem 9** and **Theorem 10**: $\mathcal{R}$-localities (`IsLocality`), $\mathcal{Q}$-local
     closure (`IsQLocallyClosed`), analogical constraints $\mathcal{A}_{AB}$ and
     $\mathcal{A}_{AB}^{(C_1, C_2)}$ (`analogicalConstraints`, `analogicalCloneConstraints`,
     `anticAnalogicalConstraints`, `anticAnalogicalCloneConstraints`), and the primal and dual
     characterizations of classes of analogical classifiers and definable sets of analogical
     constraints (`isDefinableByAnalogicalCloneConstraints_iff`,
     `isDefinableByAnalogicalConstraints_iff`, `isDefinableByAnticAnalogicalCloneConstraints_iff`,
     `isDefinableByAnticAnalogicalConstraints_iff`, `isAnalogicalCloneConstraintDefinable_iff`,
     `isAnalogicalConstraintDefinable_iff`, `isAnticAnalogicalCloneConstraintDefinable_iff`,
     `isAnticAnalogicalConstraintDefinable_iff`).

4. **Explicit Description of Boolean Analogical Classifiers (Section 5)**:
   - Outer negation $\overline{f}$, inner negation $f^{\mathrm{n}}$, dual $f^{\mathrm{d}}$,
     relation negation $\overline{R}$, elementary Boolean operations, and the five closed classes
     $\mathsf{C}$ (`classC`), $\mathsf{I}$ (`classI`), $\mathsf{N}$ (`classN`),
     $\mathsf{\Omega(1)}$ (`classOmegaOne`), and $\mathsf{L}$ (`classL`).
   - **Lemma 11** (`pol_eq_dualSet_pol_negRel`), **Fact 12** (`idOp_mem_pol_iff`,
     `negOp_mem_pol_iff`, `constOp_mem_pol_of_const_mem`), **Lemma 13**
     (`not_mem_pol_boolAnalogy_of_idOp_or_negOp_not_mem`,
     `tripleSumOp_not_mem_pol_boolAnalogy_of_xorOp_not_mem`,
     `medianOp_not_mem_pol_boolAnalogy_of_andOp_or_orOp_not_mem`), **Lemma 14**
     (`pol_boolAnalogy_eq_classC_of_idOp_not_mem_of_negOp_not_mem`,
     `pol_eq_classC_of_idOp_not_mem_of_negOp_not_mem`), and general $\mathsf{I}$-minor elimination
     theorems for arbitrary arities $n \in \mathbb{N}_+$.
   - **Propositions 15–24** and **Table 1**: complete determination of
     $\mathsf{AP}(R_i, R_j) = \mathrm{Pol}(R_i, R_j')$ for all $25$ pairs
     $(R_i, R_j) \in \{R_1, R_2, R_3, R_4, R_5\}^2$
     (`analogicalClassifiers_boolR1_boolR1`..`analogicalClassifiers_boolR5_boolR5`,
     `analogicalClassifiers_eq_classC_of_mem`, `analogicalClassifiers_boolAnalogy_table`).

## Section-to-Module Mapping

| Paper Section | Lean Module | Primary Declarations |
| :--- | :--- | :--- |
| Section 2: Core Types & Polarities | `Papers/arxiv_2205_04593/Defs.lean`, `Papers/arxiv_2205_04593/Basic.lean` | `MultiFunc`, `compSet`, `IsClone`, `IsMinion`, `IsClonoid`, `RelConstraint`, `Preserves`, `pol`, `inv`, `galoisConnection_pol_inv` |
| Section 2: Theorems 1–3 | `Papers/arxiv_2205_04593/GaloisTheory.lean` | `isDefinableByConstraints_iff_isLocallyClosed_isMinion`, `isDefinableByArityConstraints_iff_isMLocallyClosed_isMinion`, `isDefinableByFunctions_iff`, `isDefinableByNaryFunctions_iff`, `isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid` |
| Section 2 & Section 4: Theorem 4 & Theorems 9–10 | `Papers/arxiv_2205_04593/AnalogicalGalois.lean` | `isCloneConstraintDefinable_iff`, `IsQLocallyClosed`, `isDefinableByAnalogicalCloneConstraints_iff`, `isDefinableByAnticAnalogicalCloneConstraints_iff`, `isAnalogicalCloneConstraintDefinable_iff`, `isAnticAnalogicalCloneConstraintDefinable_iff`, `bool_galois_nonvacuity` |
| Section 3: Analogy Models, Postulates & Example 5 | `Papers/arxiv_2205_04593/Basic.lean`, `Papers/arxiv_2205_04593/AnalogyModels.lean` | `boolR1`..`boolR5`, `IsLepageAnalogy`, `IsTermJustification`, `IsAnticHeterogeneousProportion`, `anticAnalogyModel`, `anticAnalogies`, `exists_not_hasExtremePermutation_anticAnalogyModel` |
| Section 4: Analogical Classifiers, Derived Relations, Definition 6, Proposition 7 & Example 8 | `Papers/arxiv_2205_04593/Defs.lean`, `Papers/arxiv_2205_04593/Basic.lean` | `IsAnalogyPreserving`, `analogicalClassifiers`, `derivedRel`, `analogicalClassifiers_eq_pol_derivedRel`, `derivedRel_boolR1`..`derivedRel_boolR5` |
| Section 5: Boolean Operations & Closed Classes | `Papers/arxiv_2205_04593/BooleanOperations.lean` | `negTuple`, `outerNeg`, `innerNeg`, `dualOp`, `negRel`, `classC`, `classI`, `classN`, `classOmegaOne`, `classL` |
| Section 5: Duality, $C$-Minors & Elimination (Lemmas 11, 13, 14 & Fact 12) | `Papers/arxiv_2205_04593/BooleanMinors.lean` | `pol_eq_dualSet_pol_negRel`, `IsCMinor`, `not_mem_of_idOp_or_negOp_not_mem`, `pol_boolAnalogy_eq_classC_of_idOp_not_mem_of_negOp_not_mem`, `exists_classI_minor_of_not_mem_classN`, `nandOp_not_mem_classN_and_not_isCMinor_classI` |
| Section 5: Propositions 15–24 & Table 1 | `Papers/arxiv_2205_04593/BooleanClassifiers.lean` | `isClone_classL`, `analogicalClassifiers_boolR1_boolR1`..`analogicalClassifiers_boolR5_boolR5`, `analogicalClassifiers_eq_classC_of_mem`, `boolClassifierTable`, `analogicalClassifiers_boolAnalogy_table` |

## Formalization Notes

This section records minor statement and proof discrepancies encountered while formalizing
Miguel Couceiro and Erkko Lehtonen, *Galois theory for analogical classifiers*
(`arXiv:2205.04593v1`, `ArxivVersion.tex`), together with the
corresponding Lean counterexamples and repaired formulations.

---

### 1. Quantifier Scope in the Prose Summary of Local Closure for Function Classes (Section 2, line 222)

- **Source location (`arXiv:2205.04593v1`)**: Section 2, line 222, in relation to
  Theorem 1(i) (lines 270–276) and Theorem 3 (lines 305–310).
- **Description**:
  After defining a class $\mathcal{C} \subseteq \mathcal{F}_{AB}$ to be $m$-locally closed when any
  $f \in \mathcal{F}_{AB}^{(n)}$ agreeing with members of $\mathcal{C}$ on every subset
  $S \subseteq A^n$ of size at most $m$ belongs to $\mathcal{C}$ (line 221), line 222 summarizes the
  definition of local closure from Couceiro and Foldes (2005) and Couceiro (2006) by stating:
  *"A set $\mathcal{C}$ is said to be locally closed if it is $m$-locally closed for every positive
  integer $m$."*
  Read literally with the universal quantifier $\forall m \ge 1$ outside the local-closure
  implication, this requires $\mathcal{C}$ to be $1$-locally closed, $2$-locally closed, etc.
  simultaneously. Under that reading, Theorem 1(i) (*"$C$ is definable by constraints if and only if
  $C$ is a locally closed minion"*) does not hold for constraints of arity greater than $1$: on
  $A = B = \{0, 1\}$, the class $\mathcal{C} = \mathrm{Pol}\{(R_5, R_5)\} = \mathsf{L}$ of affine
  Boolean functions is definable by the arity-$4$ constraint $(R_5, R_5)$, yet is not $1$-locally
  closed because binary conjunction agrees with a constant function in $\mathcal{C}$ on every
  $1$-element subset of $\{0, 1\}^2$ while failing to preserve $(R_5, R_5)$.
- **Lean counterexample**:
  - `Papers.arxiv_2205_04593.IsPaperLiteralLocallyClosed`
  - `Papers.arxiv_2205_04593.isDefinableByConstraints_pol_boolR5`
  - `Papers.arxiv_2205_04593.not_isPaperLiteralLocallyClosed_pol_boolR5`
  (`Papers/arxiv_2205_04593/AnalogicalGalois.lean`)
- **Repaired formulation**:
  Following the definition in Couceiro and Foldes (2005), `Papers.arxiv_2205_04593.IsLocallyClosed`
  places the finite-subset quantifier inside the hypothesis on $f$ ($f \in \mathcal{C}$ whenever $f$
  agrees with some $n$-ary member of $\mathcal{C}$ on every finite subset $S \subseteq A^n$,
  equivalently on every subset of size at most $m$ for all $m \ge 1$). Under this definition,
  Theorem 1(i) (`Papers.arxiv_2205_04593.isDefinableByConstraints_iff_isLocallyClosed_isMinion`)
  and Theorem 3
  (`Papers.arxiv_2205_04593.isDefinableByCloneConstraints_iff_isLocallyClosed_isClonoid`) hold
  unconditionally.

---

### 2. Phrasing of $n$-Local Closure for Relational Constraint Sets (Section 2, line 283)

- **Source location (`arXiv:2205.04593v1`)**: Section 2, line 283, in relation to
  Theorem 2(i)–(ii) (lines 286–293), Theorem 4 (lines 320–326), and Theorem 10
  (lines 566–578).
- **Description**:
  Line 283 summarizes the dual local-closure condition on a set of relational constraints
  $\mathcal{Q} \subseteq \mathcal{R}_{AB}$ by writing:
  *"A set $\mathcal{Q}$ of constraints on $A$ and $B$ is $n$-locally closed if it contains every
  relaxation of its members whose antecedent has size at most $n$, and it is locally closed if it is
  $n$-locally closed for every positive integer $n$."*
  Read literally as a condition only on relaxations of constraints already in $\mathcal{Q}$, every
  set $\mathcal{Q}$ that is closed under relaxations automatically satisfies the condition for every
  $n \ge 1$, making the right-hand side of Theorem 2(ii) independent of $n$. On $A = B = \{0, 1\}$
  with $n = 1$, the invariant constraint class $\mathcal{Q} = \mathrm{Inv}\{+\}$ of binary addition
  modulo $2$ contains the binary equality and empty constraints and is closed under relaxations and
  conjunctive minors, yet is not definable by any set of unary Boolean functions; similarly, under
  the repaired $n$-local closure predicate, outer universal quantification over $n \ge 1$ fails
  Theorem 2(i) on $\mathcal{Q} = \mathrm{Inv}\{\wedge\}$.
- **Lean counterexample**:
  - `Papers.arxiv_2205_04593.IsPaperLiteralNLocallyClosedConstraintSet`
  - `Papers.arxiv_2205_04593.IsClosedUnderRelaxations.isPaperLiteralNLocallyClosedConstraintSet`
  - `Papers.arxiv_2205_04593.not_isDefinableByNaryFunctions_one_inv_xorMultiFunc`
  - `Papers.arxiv_2205_04593.not_isNLocallyClosedConstraintSet_one_inv_andMultiFunc`
  (`Papers/arxiv_2205_04593/AnalogicalGalois.lean`)
- **Repaired formulation**:
  Following Couceiro and Foldes (2005) and Couceiro (2006),
  `Papers.arxiv_2205_04593.IsNLocallyClosedConstraintSet` requires that any constraint
  $(R, S) \in \mathcal{R}_{AB}$ belongs to $\mathcal{Q}$ whenever every relaxation $(R', S')$ of
  $(R, S)$ whose antecedent $R'$ has cardinality at most $n$ belongs to $\mathcal{Q}$ (and
  `Papers.arxiv_2205_04593.IsLocallyClosedConstraintSet` requires that $(R, S) \in \mathcal{Q}$
  whenever every finite-antecedent relaxation of $(R, S)$ belongs to $\mathcal{Q}$). Under this
  definition, Theorem 2(i) (`Papers.arxiv_2205_04593.isDefinableByFunctions_iff`), Theorem 2(ii)
  (`Papers.arxiv_2205_04593.isDefinableByNaryFunctions_iff`), Theorem 4
  (`Papers.arxiv_2205_04593.isCloneConstraintDefinable_iff`), and Theorem 10
  (`Papers.arxiv_2205_04593.isAnalogicalCloneConstraintDefinable_iff`,
  `Papers.arxiv_2205_04593.isAnalogicalConstraintDefinable_iff`) hold unconditionally.

---

### 3. Extreme Permutation Remark for General Analogy Models (Section 3, line 353)

- **Source location (`arXiv:2205.04593v1`)**: Section 3, line 353, in relation to
  Example 5 (lines 361–406).
- **Description**:
  After introducing Antić's algebraic justification framework for analogical proportions
  (lines 346–352), line 353 remarks: *"Note that every analogy fulfills internal reversal and
  extreme permutation."* While every Antić analogy model satisfies internal reversal
  ($a : b :: c : d \implies b : a :: d : c$), extreme permutation
  ($a : b :: c : d \implies d : b :: c : a$, defined on line 342) does not hold in general, even
  for Antić's formal model of analogy over a first-order structure (with a countably infinite
  variable supply $\mathbb{N}$, or any nonempty variable set), when central permutation is absent:
  on `Fin 3` equipped with the constant unary operation $x \mapsto 0$, $(0, 1, 0, 2)$ is an Antić
  analogical proportion whereas $(2, 1, 0, 0)$ is not. Likewise, in Example 5, Antić's Boolean
  analogy models $R_1, R_2, R_3$ do not satisfy extreme permutation: $(1, 0, 0, 0) \in R_1, R_2$
  while $(0, 0, 0, 1) \notin R_1, R_2$, and $(0, 1, 1, 1) \in R_3$ while $(1, 1, 1, 0) \notin R_3$.
- **Lean counterexample**:
  - `Papers.arxiv_2205_04593.exists_not_hasExtremePermutation_anticAnalogyModel`
  - `Papers.arxiv_2205_04593.exists_mem_anticAnalogies_not_hasExtremePermutation`
  - `Papers.arxiv_2205_04593.not_hasExtremePermutation_boolR1`
  - `Papers.arxiv_2205_04593.not_hasExtremePermutation_boolR2`
  - `Papers.arxiv_2205_04593.not_hasExtremePermutation_boolR3`
  (`Papers/arxiv_2205_04593/AnalogyModels.lean`)
- **Repaired formulation**:
  Every single-domain Antić analogy model satisfies internal reversal
  (`Papers.arxiv_2205_04593.hasInternalReversal_anticAnalogyModel`), symmetry
  ($a : b :: c : d \implies c : d :: a : b$,
  `Papers.arxiv_2205_04593.isAnalogySymmetric_anticAnalogyModel`), external reversal
  ($a : b :: c : d \implies d : c :: b : a$,
  `Papers.arxiv_2205_04593.hasExternalReversal_anticAnalogyModel`), and reflexivity
  (`Papers.arxiv_2205_04593.isAnalogyReflexive_anticAnalogyModel`), while extreme permutation
  holds for $R_4$ and $R_5$ (`Papers.arxiv_2205_04593.hasExtremePermutation_boolR4`,
  `Papers.arxiv_2205_04593.hasExtremePermutation_boolR5`) and for any relation satisfying
  symmetry and central permutation
  (`Papers.arxiv_2205_04593.hasExtremePermutation_of_symmetric_centralPermutation`).

---

### 4. $\mathsf{I}$-Minor Exclusion Set in Proposition 22 and Pair $(R_3, R_4)$ in Proposition 24 (Section 5, lines 994 and 1059)

- **Source location (`arXiv:2205.04593v1`)**: Section 5, proof of Proposition 22 (line 994) and
  displayed list of pairs in Proposition 24 (line 1059) compared with Table 1 (line 595).
- **Description**:
  1. In the proof of Proposition 22 ($\mathsf{AP}(R_2, R_3) = \mathsf{AP}(R_3, R_2) = \mathsf{N}$,
     lines 985–995), after noting that $\mathrm{id}, +, \leftrightarrow, \nrightarrow, \rightarrow
     \notin \mathrm{Pol}(R_2, R_3')$, line 994 states: *"Any other function has an $\mathsf{I}$-minor
     in $\{+, \leftrightarrow, \nrightarrow, \rightarrow\}$."* Because every operation in
     $\mathsf{I}$ (projections and constants) is monotone on $\{0, 1\}$, any $\mathsf{I}$-minor of
     the antitone Sheffer functions $\uparrow$ (`nandOp`) and $\downarrow$ (`norOp`) is antitone,
     so $\uparrow$ and $\downarrow$ do not have $\mathsf{I}$-minors in
     $\{\mathrm{id}, +, \leftrightarrow, \rightarrow, \nrightarrow\}$. Instead, every Boolean
     function outside $\mathsf{N}$ has an $\mathsf{I}$-minor in
     $\{\mathrm{id}, \uparrow, \downarrow\}$, and both $\uparrow$ and $\downarrow$ are directly
     excluded from $\mathrm{Pol}(R_2, R_3')$, which establishes the stated conclusion
     $\mathsf{AP}(R_2, R_3) = \mathsf{AP}(R_3, R_2) = \mathsf{N}$.
  2. In Proposition 24 (line 1059), the displayed list of pairs $(R, S)$ with
     $\mathsf{AP}(R, S) = \mathsf{C}$ lists seven pairs and omits $(R_3, R_4)$, which appears in
     Table 1 (line 595) with value $\mathsf{AP}(R_3, R_4) = \mathsf{C}$.
- **Lean counterexamples and declarations**:
  - `Papers.arxiv_2205_04593.nandOp_not_mem_classN_and_not_isCMinor_classI`
  - `Papers.arxiv_2205_04593.norOp_not_mem_classN_and_not_isCMinor_classI`
  - `Papers.arxiv_2205_04593.exists_classI_minor_of_not_mem_classN`
  (`Papers/arxiv_2205_04593/BooleanMinors.lean`)
  - `Papers.arxiv_2205_04593.nandOp_not_mem_pol_boolR2_boolR3`
  - `Papers.arxiv_2205_04593.norOp_not_mem_pol_boolR2_boolR3`
  - `Papers.arxiv_2205_04593.analogicalClassifiers_boolR2_boolR3`
  - `Papers.arxiv_2205_04593.analogicalClassifiers_boolR3_boolR2`
  - `Papers.arxiv_2205_04593.analogicalClassifiers_boolR3_boolR4`
  - `Papers.arxiv_2205_04593.analogicalClassifiers_eq_classC_of_mem`
  - `Papers.arxiv_2205_04593.analogicalClassifiers_boolAnalogy_table`
  (`Papers/arxiv_2205_04593/BooleanClassifiers.lean`)
