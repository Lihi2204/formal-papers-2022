# Some Results on Factorization of Monoids (`arXiv:2203.02422v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Some Results on Factorization of Monoids*
- **Author(s)**: Zsolt Adam Balogh and Tamar Mesablishvili
- **Source**: https://arxiv.org/abs/2203.02422v1
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Authors**: Zsolt Adam Balogh and Tamar Mesablishvili
- **Paper**: *Some Results on Factorization of Monoids*, `arXiv:2203.02422v1` (submitted
  2022-03-04, CC0-1.0; published in *Journal of Algebra and Its Applications*, 2023, DOI
  `10.1142/s0219498824501184`)
- **Umbrella module**: `Papers.arxiv_2203_02422` (`Papers/arxiv-2203.02422.lean`)
- **Namespace**: `Papers.arxiv_2203_02422`
- **Axioms**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero
  `sorry`s and zero extra axioms.

## Scope

This formalization covers all definitions, theorems, propositions, lemmas, corollaries, remarks,
and worked examples across Sections 2, 3, and 4 of `arXiv:2203.02422v1`, using canonical Mathlib
and TauCeti carriers (`Submonoid`, `Subgroup Mˣ`, `Units`, `Monoid.End`, `MulOpposite`,
`Pointed`, `CategoryTheory.ActionCategory`, `CategoryTheory.Grpd`,
`CategoryTheory.ConnectedComponents`, `CategoryTheory.isomorphismClasses`,
`TauCeti.finiteProjectiveModules`). Three minor statement discrepancies observed during
formalization (in the proper-factorization remark in Section 2 (2.1), Theorem 3.6, and
Theorem 3.9) are documented with compiling Lean witnesses and amended statements in
`## Formalization Notes`.

## Section-to-Module Map

| Paper section / items | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`2.1`–`2.17`): Definitions & sets (`2.1`), Propositions 2.3, 2.5, 2.6, 2.7, 2.9, 2.10, 2.14, Theorems 2.12, 2.13, 2.15, 2.17, Remark 2.16, Examples 2.2, 2.4, 2.8, 2.11 | `Papers/arxiv_2203_02422/Factorization.lean` | `IsFactorization`, `IsProperFactorization`, `facSet`, `facOver`, `leftFactor`, `rightFactor`, `LeftDescentCocycle`, `RightDescentCocycle`, `LeftDescentCohomology`, `isFactorization_iff_exists_left_right`, `isFactorization_iff_kernelPair`, `isFactorization_ofUnits_of_leftDescentCocycle`, `LeftDescentCocycle.dagger_eq_rightFactor`, `leftDescentCocycleEquivFacOver` |
| Section 2 (`2.18`–`2.22`) & Section 4 (`4.1`–`4.3`): Theorems 2.18, 2.22, 4.2, Lemma 2.19, Propositions 2.20, 2.21, Corollary 4.3, Example 4.1 (conical monoid $K(R)$) | `Papers/arxiv_2203_02422/UnitDescent.lean` | `unitDescentCocycleSet`, `unitDescentCocyclePointedIsoFacOver`, `conjugateSubmonoid`, `isFactorization_conjugateSubmonoid`, `isAConjugate_iff_isMConjugate_of_isFactorization`, `leftDescentCohomologySetoid_iff_isConjugate`, `unitDescentGroupoidIso`, `unitDescentCohomologyEquivConnectedComponents`, `IsConical`, `ProjectiveIsoMonoid`, `cardinal_facOver_le_one_of_isConical`, `facOver_eq_singleton_of_isConical` |
| Section 3 (`3.1`, `3.7`) & Section 4 (`4.4`–`4.5`): Remark 3.1, Proposition 3.7, Theorems 4.4, 4.5 | `Papers/arxiv_2203_02422/SemidirectProduct.lean` | `endOpHom`, `endUnitsHom`, `cohomologyZero`, `OneCocycle`, `Cohomologous`, `NonAbelianH1`, `MonoidSemidirect`, `oneCocycleEquivRightSection`, `nonAbelianH1RightSectionPointedIso`, `innerAction`, `semidirectInnerMulEquiv`, `oneCocycleInnerPointedIso`, `nonAbelianH1InnerPointedIso` |
| Section 3 (`3.2`–`3.6`): Lemmas 3.2, 3.5, Theorems 3.3, 3.6, Corollary 3.4 | `Papers/arxiv_2203_02422/NormalFactorization.lean` | `IsLeftNormalIn`, `IsLeftNormalFactorization`, `isLeftNormalIn_univ_iff_of_isFactorization`, `inducedAction`, `semidirectMulEquivOfIsLeftNormal`, `isLeftNormalFactorization_tfae`, `exists_mulEquiv_monoidSemidirect_iff`, `splitHom_factorization_iff_existsUnique_ker`, `leftNormalGroupFactorizationEquivCocycle`, `leftNormalGroupDescentCocycleEquivSubmonoidRetraction`, `leftNormalGroupDescentCocycleEquivSplitEpiQuotient` |
| Section 3 (`3.8`–`3.9`): Equation (3.1), Theorems 3.8, 3.9 | `Papers/arxiv_2203_02422/SemidirectComplements.lean` | `oneCocycleOpEquivLeftDescent`, `oneCocycleUnitsComplement`, `oneCocycleUnitsPointedIsoFacOver`, `oneCocycleUnitsGroupoidIso`, `nonAbelianH1UnitsPointedIsoIsomorphismClasses`, `nonAbelianH1UnitsPointedIsoConnectedComponents` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2203_02422'
```

## Formalization Notes

The notes below record minor statement discrepancies observed in Zsolt Adam Balogh and Tamar
Mesablishvili, *Some Results on Factorization of Monoids* (`arXiv:2203.02422v1`). Each entry below
identifies the section and statement in the paper, provides a compiling Lean witness on genuine
monoids, and documents the amended statement proved in Lean.

### 1. Theorem 3.6 — split-epimorphism quotient and section map (Section 3)

- **Source statement**: Theorem 3.6 states a bijective correspondence between:
  - (i) left normal factorizations $(A, B)$ of $M$ with $A$ a group,
  - (ii) left normal descent 1-cocycles $q : M \to A$ with $A$ a group, and
  - (iii) (printed with repeated label `(ii)`) split epimorphisms
    $B \xrightarrow{s} M \xrightarrow{p} B$ satisfying Condition (ii) of Lemma 3.5, via the table
    arrow $q \mapsto (q^\dagger, \iota_{\mathrm{Ker}(q^\dagger)})$.
- **Note**:
  1. **Section map**: For a left normal descent 1-cocycle $q : M \to A$ with $A$ a group,
     $q^\dagger : M \to \mathrm{Ker}(q)$ has codomain $\mathrm{Ker}(q)$ and kernel $A$, so its
     splitting section is the inclusion $\iota_{\mathrm{Ker}(q)} : \mathrm{Ker}(q) \hookrightarrow M$,
     not $\iota_{\mathrm{Ker}(q^\dagger)} : A \hookrightarrow M$ (whose composition with $q^\dagger$
     is trivial).
  2. **Isomorphism quotient**: Without quotienting split epimorphisms $(B, p, s)$ by isomorphism
     over $M$ (an isomorphism $e : B_1 \xrightarrow{\sim} B_2$ with $e \circ p_1 = p_2$ and
     $s_2 \circ e = s_1$), or equivalently restricting to submonoid retractions
     $(B \le M, p : M \to B, p \circ \iota_B = \mathrm{id}_B)$, the correspondence fails to be
     injective even for a fixed codomain $B = M$.
- **Lean witness**: `Papers.arxiv_2203_02422.not_injective_unquotiented_splitEpi_zmodThree` in
  `Papers/arxiv_2203_02422/NormalFactorization.lean` constructs two distinct split epimorphisms
  $(\mathrm{id}, \mathrm{id}) \ne (\mathrm{inv}, \mathrm{inv})$ on the group
  `Multiplicative (ZMod 3)` (both with codomain `M`), shows that both satisfy Condition (ii) of
  Lemma 3.5, are isomorphic as split epimorphisms via inversion, and map to the same submonoid
  retraction, left normal descent 1-cocycle, and factorization $(\{1\}, M)$.
- **Amended formalization**:
  - `Papers.arxiv_2203_02422.LeftDescentCocycle.daggerHom_comp_subtype` verifies
    $q^\dagger \circ \iota_{\mathrm{Ker}(q)} = \mathrm{id}_{\mathrm{Ker}(q)}$.
  - `Papers.arxiv_2203_02422.leftNormalGroupFactorizationEquivCocycle`,
    `Papers.arxiv_2203_02422.leftNormalGroupDescentCocycleEquivSubmonoidRetraction`, and
    `Papers.arxiv_2203_02422.leftNormalGroupDescentCocycleEquivSplitEpiQuotient` establish the
    strict bijections among (i), (ii), submonoid retractions, and isomorphism classes of split
    epimorphisms (`Papers.arxiv_2203_02422.SplitEpiQuotient M`).

### 2. Theorem 3.9 — image versus kernel formula (Section 3)

- **Source statement**: Theorem 3.9 writes the object assignment of the groupoid isomorphism
  $\mathcal{Z}^1(B, U(A)) /\!/ U(A) \simeq \mathrm{FAC}(A / A\varphi B) /\!/ U(A)$ as
  $\chi \mapsto \mathrm{Im}(\overline{\chi})$, where $\overline{\chi} : A\varphi B \to A$ is
  defined by $\overline{\chi}(ab) = a\chi(b)^{-1}$.
- **Note**: This conflates two maps from earlier in Section 3:
  - the section $\overline{\chi} : B \to A\varphi B$, $b \mapsto \chi(b)b$ of Proposition 3.7,
    whose **image** is the complement $\{\chi(b)b \mid b \in B\} \in \mathrm{FAC}(A / A\varphi B)$,
    and
  - the descent 1-cocycle $A\varphi B \to A$, $ab \mapsto a\chi(b)^{-1}$ from the proof of
    Theorem 3.8, whose **kernel** is $\{\chi(b)b \mid b \in B\}$.
  The image of $ab \mapsto a\chi(b)^{-1}$ is all of $A$ (identified with $A \cdot 1_B \le A\varphi B$),
  which is not a complement of $A$ in $A\varphi B$ whenever $B$ is nontrivial.
- **Lean witness**: `Papers.arxiv_2203_02422.range_descentMap_eq_inlRange` and
  `Papers.arxiv_2203_02422.image_descentMap_not_mem_facOver` in
  `Papers/arxiv_2203_02422/SemidirectComplements.lean` prove that for any action
  $\varphi : B \to \mathrm{End}(A)$ with nontrivial $B$ and any $\chi \in \mathcal{Z}^1(B, U(A))$,
  the image of $ab \mapsto a\chi(b)^{-1}$ equals `inlRange φ` and does not lie in
  `facOver (inlRange φ)`.
- **Amended formalization**: `Papers.arxiv_2203_02422.oneCocycleUnitsComplement_eq_kerSubmonoid`
  and `Papers.arxiv_2203_02422.oneCocycleUnitsComplement_eq_mrange_rightSection` verify that both
  the kernel of $ab \mapsto a\chi(b)^{-1}$ and the image of the section $b \mapsto \chi(b)b$ equal
  `Papers.arxiv_2203_02422.oneCocycleUnitsComplement φ χ`, which yields the groupoid isomorphism
  `Papers.arxiv_2203_02422.oneCocycleUnitsGroupoidIso` and the pointed $\pi_0$ bijections
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsPointedIsoIsomorphismClasses` and
  `Papers.arxiv_2203_02422.nonAbelianH1UnitsPointedIsoConnectedComponents`.

### 3. Proper factorization remark (Section 2, 2.1)

- **Source text**: Section 2 (2.1) states that $(A, B)$ is a proper factorization of $M$ "if $A$,
  and then also $B$, is a proper submonoid of $M$."
- **Note**: For any nontrivial monoid $M$, the trivial factorization $(\{1_M\}, M)$ has
  $A = \{1_M\} \ne M$ proper while $B = M$ is not proper; the implication "$A$ proper $\implies$
  $B$ proper" holds only when $A$ is also nontrivial ($A \ne \{1_M\}$).
- **Lean witness**: `Papers.arxiv_2203_02422.isFactorization_bot_top` and
  `Papers.arxiv_2203_02422.IsFactorization.eq_bot_iff_eq_top` in
  `Papers/arxiv_2203_02422/Factorization.lean` show that `IsFactorization ⊥ ⊤` holds for every
  monoid `M`, while `A = ⊥ ↔ B = ⊤` and `A = ⊤ ↔ B = ⊥`.
- **Amended formalization**: `Papers.arxiv_2203_02422.IsProperFactorization A B` is defined
  symmetrically as `IsFactorization A B ∧ A ≠ ⊤ ∧ B ≠ ⊤`, and
  `Papers.arxiv_2203_02422.IsFactorization.nontrivial_ne_top_iff` proves
  `(A ≠ ⊥ ∧ A ≠ ⊤) ↔ (B ≠ ⊥ ∧ B ≠ ⊤)`.

*(Minor typographical slips that do not affect mathematical statements — such as
$\mathrm{FAC}(\mathbb{E}/\mathbb{Z}) = \emptyset$ at the end of Example 2.8 for
$\mathrm{FAC}(\mathbb{E}/\mathbb{N}_0) = \emptyset$, and $\mathcal{D}_l(M, U(A))$ in the proof
of Theorem 4.2 for $\mathcal{D}_l^{u,B}(M, A)$ — are handled directly in the corresponding
proofs.)*
