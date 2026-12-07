# Semigroups of Straight Left Inverse Quotients (`arXiv:2205.01405`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Victoria Gould and Georgia Schneider,
*"Semigroups of straight left inverse quotients"*, `arXiv:2205.01405v1` (submitted `2022-05-03`,
`main.tex`).

## Source & Attribution

- **Title**: *Semigroups of straight left inverse quotients*
- **Author(s)**: Victoria Gould, Georgia Schneider
- **Copyright**: Copyright © 2022 Victoria Gould, Georgia Schneider (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2205.01405 (`arXiv:2205.01405v1`); arXiv math.RA (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Every formalizable definition, lemma, theorem, corollary, and example across Sections 1–4 of
`main.tex` is formalized and proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry` declarations and zero external
axiom extensions:

- **Preorder quotients, $\mathcal{L}^*$, and right ample prerequisites (`RightAmple.lean`)**:
  Develops the paper-local algebraic prerequisites built on
  `PaperLib.GroupTheory.Semigroup.LeftAmple` via `MulOpposite` duality: preorder quotient
  posets and meet-semilattice GLB helpers (`PreorderQuot`), Green's $\le_{\mathcal{L}^*}$ and
  $\mathcal{L}^*$ relations (`GreenLStarLE`, `GreenLStar`, `GreenLStarPoset`,
  `IdempotentGreenLStarPoset`), right ample semigroups (`IsRightAmple`, `IsRightAmple.starOp`,
  `IsRightAmpleUnaryOp`), and two-sided ample semigroups (`IsAmple`).
- **Left I-orders, straightness, and Fountain–Gould orders (`LeftIOrder.lean`)**: Formalizes
  left I-orders and straight left I-orders (Definition 1.1), the $\mathcal{L}$-class intersection
  criterion (Lemma 2.1), the implication from left Fountain–Gould orders to straight left
  I-orders (Lemma 2.2), the bicyclic right-unit counterexample to the converse (Example 2.3),
  automatic straightness in completely semisimple inverse semigroups with ascending chain condition
  on $\le_{\mathcal{J}}$ (Theorem 2.4) and finite inverse semigroups (Corollary 2.5),
  the non-straight left I-order of surjective partial bijections on a countably infinite set
  (Example 2.6), and coincidence with left Fountain–Gould orders in Clifford semigroups
  (Example 2.7).
- **Quotient inverse semigroup construction (`QuotientConstruction.lean`)**: Formalizes the meet
  semilattice $Q / \mathcal{L}$ on canonical `Semigroup.GreenLPoset` (Lemma 3.1),
  internalized equality and product criteria (Lemmas 3.2–3.6), and the construction of the inverse
  semigroup $P = \Sigma / {\sim}$ (Roadmap 3.8 and Lemmas 3.9–3.15).
- **Canonical embedding and general characterization (`MainCharacterization.lean`)**: Constructs the
  canonical embedding $\phi : S \to_{\mathrm{n}*} P$ (Lemma 3.16), proves that $\mathcal{R}^P$
  and $\le_{\mathcal{L}^P}$ pull back to $\mathcal{R}'$ and $\le_l$ (Lemmas 3.17 and 3.18),
  establishes that $P$ is a semigroup of straight left I-quotients of $S \phi$ (Lemma 3.19),
  proves the full necessary-and-sufficient characterization (Theorem 3.7), and verifies joint
  satisfiability on the non-commutative, non-regular upper-triangular subsemigroup
  `bicyclicUpperSubsemigroup` of the bicyclic monoid.
- **Right ample and two-sided ample specializations (`AmpleOrders.lean`)**: Formalizes the
  idempotent and right ample preliminary lemmas (Lemmas 4.2–4.5 and Lemma 4.7), proves the
  unary straight left I-order characterization for right ample semigroups (Theorem 4.6),
  proves directly that every bi-unary ample left I-order is straight, deduces the Ore-type
  characterization for two-sided ample semigroups (Corollary 4.8), and verifies joint
  satisfiability on `bicyclicUpperSubsemigroup`.

## Section-to-Module Mapping

| Source section (`main.tex`) | Lean module | Key declarations |
| :--- | :--- | :--- |
| Section 1: Definition 1.1 | `LeftIOrder.lean` | `IsLeftIOrder`, `IsStraightLeftIOrder`, `IsLeftIOrderHom`, `IsStraightLeftIOrderHom`, `IsLiteralSRelLeftIOrder`, `not_isLiteralSRelLeftIOrder_multiplicativeNat` |
| Section 2: Lemma 2.1 | `LeftIOrder.lean` | `intersectLClass`, `intersectLClass_hom` |
| Section 2: Lemma 2.2 | `LeftIOrder.lean` | `IsLeftFountainGouldOrder`, `isStraightLeftIOrder_of_isLeftFountainGouldOrder` |
| Section 2: Example 2.3 | `LeftIOrder.lean` | `bicyclicRightUnitSubsemigroup`, `bicyclicRightUnit_isStraightLeftIOrder`, `bicyclicRightUnit_not_isLeftFountainGouldOrder` |
| Section 2: Theorem 2.4 | `LeftIOrder.lean` | `GreenJPoset`, `greenJMk`, `isStraightLeftIOrder_of_isCompletelySemisimple` |
| Section 2: Corollary 2.5 | `LeftIOrder.lean` | `isStraightLeftIOrder_of_finite` |
| Section 2: Example 2.6 | `LeftIOrder.lean` | `surjectivePartialPermSubsemigroup`, `surjectivePartialPerm_isLeftIOrder`, `surjectivePartialPerm_not_isStraightLeftIOrder` |
| Section 2: Example 2.7 | `LeftIOrder.lean` | `isLeftIOrder_iff_isLeftFountainGouldOrder_of_isCliffordSemigroup` |
| Section 3: Lemma 3.1 | `QuotientConstruction.lean` | `greenLMk_inf_eq_iff` (via `Semigroup.GreenLPoset` and `Semigroup.IsRUnipotent.greenLPosetSemilatticeInf`) |
| Section 3: Lemmas 3.2–3.6 | `QuotientConstruction.lean` | `ghrodaGould1`, `ghrodaGould1_hom`, `greenR_star_iff_greenR_mul_and_greenL`, `erDefn`, `erDefn_conseq`, `ghrodaGould2`, `ore_iff` |
| Section 3: Roadmap 3.8 & Lemmas 3.9–3.15 | `QuotientConstruction.lean` | `StraightLeftIOrderContext`, `secprops_one`–`secprops_four`, `QuotSigma`, `quotRel_equivalence`, `QuotP`, `quotPMul_eq_of_witness`, `instSemigroupQuotP`, `quotPMk_diag_eq_iff`, `quotPMk_mul_symm`, `quotPMk_mul_symm_mul`, `instInverseSemigroupQuotP` |
| Section 3: Theorem 3.7 & Lemmas 3.16–3.19 | `MainCharacterization.lean` | `StraightLeftIOrderContext.phiHom`, `StraightLeftIOrderContext.phiHom_injective`, `StraightLeftIOrderContext.phiHom_greenR_iff`, `StraightLeftIOrderContext.phiHom_greenLLE_iff`, `StraightLeftIOrderContext.phiHom_isStraightLeftIOrderHom`, `straightLeftIOrderHom_conditions`, `exists_straightLeftIQuotients_iff`, `bicyclicUpperSubsemigroup_satisfies_main` |
| Section 4: Lemmas 4.2–4.5 | `AmpleOrders.lean` | `idempotent_greenLLE_iff_greenLStarLE`, `idempotentGreenLStarPoset_semilatticeInf_spec`, `rightAmple_starOp_properties`, `isStarUnaryHom_iff_greenL_iff_greenLStar`, `subsemigroup_isStarUnary_iff_greenL_iff_greenLStar` |
| Section 4: Theorem 4.6, Lemma 4.7, & Corollary 4.8 | `AmpleOrders.lean` | `rightAmple_greenLLE_iff`, `rightAmple_greenLMk_inf_eq_iff`, `rightAmple_greenLMk_inf_mul_eq_iff`, `exists_unary_straightLeftIQuotients_iff`, `isStraightLeftIOrderHom_of_biunary_isLeftIOrderHom`, `isPlusUnaryHom_iff_greenR_iff_greenRStar`, `exists_biunary_leftIQuotients_iff`, `bicyclicUpperSubsemigroup_satisfies_ample_theorems` |

## Formalization Notes

Below we record one minor wording slip identified while formalizing **Victoria Gould and Georgia
Schneider**, *"Semigroups of straight left inverse quotients"* (`arXiv:2205.01405v1`, submitted
`2022-05-03`, `main.tex`).

---

### 1. Ambient $\mathcal{R}^Q$-Relation vs. Subsemigroup $\mathcal{R}^S$-Relation in Definition 1.1

- **Source location (`arXiv:2205.01405v1`)**:
  - Section 1, Definition 1.1 (`main.tex`, lines 152–163):
    > *"If in addition we can choose $a, b$ such that $a \, \mathcal{R} \, b$ in $S$, then we say
    > $Q$ is a semigroup of straight left I-quotients of $S$ and $S$ is a straight left I-order in
    > $Q$."*
- **Statement discrepancy**:
  In Definition 1.1, the straightness condition is written as
  $a \mathrel{\mathcal{R}} b$ in $S$ ($\mathcal{R}^S$). Throughout the remainder of the paper —
  beginning in the Abstract (*"able to take $a$ and $b$ to be $\mathcal{R}$-related in $Q$"*) and
  continuing in Lemma 2.1 ($a \mathrel{\mathcal{R}^Q} b$), Theorem 2.4, Lemma 3.2, Theorem 3.7,
  and Theorem 4.6 — straightness is the condition that every $q \in Q$ can be written as
  $q = a^{-1} b$ with $a, b \in S$ satisfying $a \mathrel{\mathcal{R}^Q} b$ in the oversemigroup
  $Q$ rather than in $S$.

  Under the literal condition $a \mathrel{\mathcal{R}^S} b$, any left I-order $S$ whose internal
  $\mathcal{R}^S$-relation is trivial cannot represent any element outside $E(Q)$, even when $Q$
  is a completely semisimple inverse semigroup with ascending chain condition on $\le_{\mathcal{J}}$
  (contradicting Theorem 2.4 under the literal reading).
- **Lean counterexample**:
  `Papers.arxiv_2205_01405.not_isLiteralSRelLeftIOrder_multiplicativeNat` in
  `Papers/arxiv_2205_01405/LeftIOrder.lean` verifies on the additive submonoid $S = \mathbb{N}$
  inside the group $Q = (\mathbb{Z}, +)$ (modeled multiplicatively via `Multiplicative ℤ` as an
  inverse semigroup, which is completely semisimple with a single $\mathcal{J}$-class) that:
  1. $S$ is a left I-order in $Q$ (`IsLeftIOrder S`) and a straight left I-order under
     $\mathcal{R}^Q$ (`IsStraightLeftIOrder S`);
  2. $Q$ is completely semisimple (`Semigroup.IsCompletelySemisimple G`); yet
  3. $S$ does not satisfy the literal condition `IsLiteralSRelLeftIOrder S` (requiring
     $a \mathrel{\mathcal{R}^S} b$), because $\mathcal{R}^{\mathbb{N}}$ is equality so
     $a^{-1} b = 0 \neq 1$ for all $a \mathrel{\mathcal{R}^{\mathbb{N}}} b$.
- **Repaired formulation**:
  `Papers.arxiv_2205_01405.IsStraightLeftIOrder` (and `IsStraightLeftIOrderHom`) in
  `Papers/arxiv_2205_01405/LeftIOrder.lean` requires `Semigroup.GreenR a b` in the ambient
  inverse semigroup $Q$, matching the Abstract and all subsequent results of `arXiv:2205.01405v1`.
