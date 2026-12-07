# Infinitary Logic Has No Expressive Efficiency Over Finitary Logic

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Infinitary Logic Has No Expressive Efficiency Over Finitary Logic* by
Matthew Harrison-Trainor and Miles Kretschmer.

## Formalization Notes

Source inspected: `main6-relative-version.tex` (`arXiv:2209.05615`,
published in *Journal of Symbolic Logic*, DOI `10.1017/jsl.2023.19`).

### 1. Fragment Closure Condition in Section 2.1 and Lemma 

- **Source location**: `main6-relative-version.tex`, Section 2.1 (lines 175–180) and
  Section 3.1.1, Lemma  (lines 300–309), together with
  clause (4) of Lemma  (lines 337–357).
- **Note**:
  In Section 2.1 (lines 175–179), a fragment $\mathbb{A}$ is defined solely by closure under
  (1) negation ($\psi \in \mathbb{A} \implies \neg\psi \in \mathbb{A}$) and
  (2) subformulas ($\psi \in \mathbb{A} \implies$ every subformula of $\psi$ lies in $\mathbb{A}$).
  In the proof of Lemma  (line 308), the universal
  quantifier case $\psi(\bar{x}) = \forall \bar{y}\,\phi(\bar{x}\bar{y}) \in \mathbb{A}$ invokes
  $\mathbb{A}$-genericity of $\mathcal{G}$ on $\exists \bar{y}\,\neg\phi(\bar{x}\bar{y})$ to infer
  $\mathcal{G} \Vdash \exists \bar{y}\,\neg\phi(\bar{a}\bar{y})$ from
  $\mathcal{G}' \Vdash \exists \bar{y}\,\neg\phi(\bar{a}\bar{y})$. Under the literal two-clause
  definition of fragment, $\exists \bar{y}\,\neg\phi$ need not belong to $\mathbb{A}$ when
  $\forall \bar{y}\,\phi \in \mathbb{A}$, and Lemma 
  (as well as `(1) → (4)` of Lemma ) does not hold in
  general without an additional closure clause.
- **Counterexample (formalized in Lean)**:
  Let $\tau = \{P_n : n \in \mathbb{N}\}$ be a countable signature of unary relation symbols
  (`Papers.arxiv_2209_05615.errLang`), let $\mathcal{A}$ be the countable structure on $\mathbb{N}$
  interpreting $P_n(k) \iff k = n$ (`Papers.arxiv_2209_05615.errStruct`), let
  $\psi = \forall x \bigvee_{n \in \mathbb{N}} P_n(x)$ (`Papers.arxiv_2209_05615.errPsi`), and
  let $\mathbb{A}$ (`Papers.arxiv_2209_05615.errLitFrag : LiteralFragmentInf errLang ℕ`) be the
  minimal set containing $\psi$ closed under (1) negation and (2) subformulas — consisting solely of
  iterated negations of $\psi$, $\bigvee_n P_n(x)$, and $P_n(x)$.
  - For every $k \in \mathbb{N}$, $\mathcal{A}$ decides $P_n(k)$ (atomic) and forces
    $\bigvee_n P_n(k)$ (witnessed by $P_k(k)$).
  - By compactness, every elementary extension $\mathcal{B} \succeq \mathcal{A}$ has an elementary
    extension $\mathcal{B}' \succeq \mathcal{B}$ containing an element $c$ realizing
    $\{\neg P_n(x) \mid n \in \mathbb{N}\}$, so $\mathcal{B} \not\Vdash \psi$ for every
    $\mathcal{B} \succeq \mathcal{A}$. Hence $\mathcal{A} \Vdash \neg\psi$, so $\mathcal{A}$
    decides $\psi$ and all its iterated negations.
  - Thus $\mathcal{A}$ is literally $\mathbb{A}$-generic under the two-clause definition and
    satisfies $\mathcal{A} \models \psi$, yet $\mathcal{A} \Vdash \neg\psi$ (so
    $\mathcal{A} \not\Vdash \psi$), and simultaneously $\mathcal{A} \Vdash^* \neg\psi$ while
    $\mathcal{A} \not\models \neg\psi$.
  - Formalized in `Papers/arxiv_2209_05615/FragmentErratum.lean` as
    `Papers.arxiv_2209_05615.literalFragment_generic_counterexample`.
- **Formalized statement**:
  Adding the standard closure clause for universal-quantifier dualization,
  (3) $\forall y\,\phi \in \mathbb{A} \implies \exists y\,\neg\phi \in \mathbb{A}$
  (`Papers.arxiv_2209_05615.FragmentInf`, field `all_dual_ex_mem'`), preserves the cardinality
  bound $|\mathbb{A}| \le \kappa$ for every infinite cardinal $\kappa$ and restores the proof
  verbatim. The amended statements are proved in `Papers/arxiv_2209_05615/WeakForcing.lean`
  (`generic_forcing_iff_realize`, `weakForcing_tfae`) and `Papers/arxiv_2209_05615/BoundedForcing.lean`
  (`boundedGeneric_forcing_iff_realize`, `boundedWeakForcing_tfae`). All subsequent theorems in
  the paper hold without modification.

## Source & Attribution

- **Title**: *INFINITARY LOGIC HAS NO EXPRESSIVE EFFICIENCY OVER FINITARY LOGIC*
- **Author(s)**: Matthew Harrison-Trainor, Miles Kretschmer
- **Copyright**: Copyright © 2023 Matthew Harrison-Trainor, Miles Kretschmer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.05615 (`arXiv:2209.05615v3`); DOI: https://doi.org/10.1017/jsl.2023.19; Journal of Symbolic Logic
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: All theorems, lemmas, corollaries, examples, and the bounded-cardinality apparatus
  of `main6-relative-version.tex` (`arXiv:2209.05615`) are
  formalized in `namespace Papers.arxiv_2209_05615`.
- **Notes on scope and remarks**:
  - In Section 2.1 / Section 3.1.1, the fragment definition used for generic structures is repaired
    with closure under universal-quantifier dualization ($\forall y\,\phi \mapsto \exists y\,\neg\phi$);
    see `## Formalization Notes` for the exact discrepancy and Lean counterexample.
  - In Remark 4.2 (connecting finitary $\exists_n / \forall_n$ sentences to $\boldsymbol{\Sigma}^0_n / \boldsymbol{\Pi}^0_n$
    classes in $\mathrm{Mod}_\tau$), the full `(1) ↔ (2)` equivalence over countable relational
    languages (`remark_vaught_finitary_exists_iff`, `remark_vaught_finitary_forall_iff`, together
    with the `L.infiniteTheory`, `ℕ`-models, and $n = 0$ clopen/quantifier-free variants) is proved
    unconditionally in `VaughtRemark.lean` via the invariant Borel López–Escobar theorem, alongside
    sharpness witnesses (`cardGe_two_modelsOf_eq_univ`,
    `not_exists_isFinitaryForall_one_equiv_cardGe_two`) showing why restriction to infinite /
    $\mathbb{N}$-structures is required.
  - In Section 3.3 (structures of cardinality $< \kappa$), the bounded-cardinality apparatus is
    formalized for arbitrary uncountable cardinals $\kappa$ exceeding the cardinality of the
    signature ($\aleph_0 < \kappa$, $|L| < \kappa$), without any regularity assumption (witnessed
    both at $\aleph_1$ and at the singular cardinal $\aleph_\omega$).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations (`Papers.arxiv_2209_05615`) |
|:--- |:--- |:--- |
| §2.1–2.2: Infinitary syntax, $\forall_n / \exists_n$ hierarchy, $\preceq_n$, $\equiv_n$, elementary amalgamation | `AlternationHierarchy.lean` | `altSigned`, `IsInfForall`, `IsInfExists`, `finitaryAltSigned`, `IsFinitaryForall`, `IsFinitaryExists`, `IsElementaryFormula`, `IsExistsOverFinitary`, `IsForallOverFinitary`, `IsQFOverFinitary`, `IsQFOverFinitaryAlt`, `IsNElementary`, `NElementaryEquivalent`, `TupleElementaryEquivalent`, `exists_elementary_amalgamation_of_elementary_maps`, `exists_elementary_amalgamation_of_tuple_equiv` |
| §4.1 prerequisites: Keisler $\exists_n$ preservation over $T$, Lemmas `lemma:amalgamation-1` & `lemma:amalgamation-2` | `AlternationPreservation.lean` | `exists_isFinitaryExists_iff_preserved_of_isNElementary`, `exists_isFinitaryForall_iff_preserved_of_isNElementary`, `exists_amalgamation_one`, `exists_amalgamation_two` |
| §3: Instability of $\mathcal{L}_{\omega_1,\omega}$ truth under elementary extensions (`theorem:alternation`) | `AlternationCounterexample.lean` | `altLang`, `AltBase`, `altBaseStruct`, `altSentence`, `isRelational_altLang`, `instCountableAltLangSymbols`, `countable_altBase`, `addStandardBlock_elementaryEmbedding`, `addNonstandardToAll_elementaryEmbedding`, `addNonstandardToRoot_elementaryEmbedding`, `theorem_alternation` |
| §3.1: Strong forcing $\Vdash$, finitary forcing, persistence, decision, no-choices (`lemma:finitary-forcing-is-truth`, `lemma:persistence`, `lemma:decision`, `lemma:no-choices`) | `Forcing.lean` | `ForcingFormula`, `StrongForcing`, `finitary_forcing_iff_realize`, `StrongForcing.of_elementaryEmbedding`, `Decides`, `exists_elementary_decides`, `strongForcing_of_decides` |
| §3.1.1 & §3.2: Fragments, generics, weak forcing $\Vdash^*$ (`lemma:forcing-is-truth-in-generics`, `lemma:equivalent-characterizations`, `corollary:strong-implies-weak`, `lemma:transfer`, `lemma:completeness`, `rem:weak-forcing-new-defn`, `corollary:quantifier-free-weak-forcing-is-truth`, `lemma:monotonicity`, `Invariance`) | `WeakForcing.lean` | `LiteralFragmentInf`, `FragmentInf`, `IsGeneric`, `exists_generic_elementaryExtension`, `generic_forcing_iff_realize`, `WeakForcing`, `weakForcing_tfae`, `StrongForcing.toWeakForcing`, `weakForcing_iff_of_elementaryEmbedding`, `weakForcing_or_not`, `quantifierFree_weakForcing_iff_realize`, `WeakForcing.of_entails`, `isGeneric_iff_weakForcing_ex`, `weakForcing_iff_of_tupleElementaryEquivalent`, `WeakForcingInf` |
| §2.1 & §3.1.1: Literal two-clause fragment formalization note witness | `FragmentErratum.lean` | `ErrRel`, `errLang`, `errStruct`, `errPsi`, `errLitFrag`, `literalFragment_generic_counterexample` |
| §3.1 Example 3.4, §3.2.1 Definability (`Force_ψ`), Lemma 3.19 (uniform oracle computability) & Corollary `cor:not-countable` ($\boldsymbol{\Sigma}^1_1$-hardness), §4.1 `lemma:n-extensions-forcing` | `Definability.lean` | `example_strongForcing_altSentence`, `ElementaryNF`, `forceNF`, `weakForcingInf_iff_realize_forceNF`, `forceNF_allAltSigned`, `exists_elementary_force_formula`, `weakForcingInf_of_isNElementary`, `treeLang`, `treeSentence`, `treeConfig`, `treeOracle`, `exists_code_treeConfig_uniform`, `exists_countable_uniform_treeWeakForcing`, `weakForcingInf_treeConfig_iff_hasPath`, `isProjectiveSigma1Hard_treeWeakForcingSet`, `not_measurableSet_treeWeakForcingSet`, `not_exists_sentenceω_equiv_weakForcing_treeSentence` |
| §3.3: Bounded-cardinality forcing (`subsection:bounded-cardinality`) | `BoundedForcing.lean` | `exists_elementary_amalgamation_card_lt`, `BoundedStrongForcing`, `exists_bounded_elementary_strongForcing_card_le`, `exists_bounded_elementary_decides_card_le`, `IsBoundedGeneric`, `exists_boundedGeneric_elementaryExtension`, `boundedGeneric_forcing_iff_realize`, `BoundedWeakForcing`, `boundedWeakForcing_tfae`, `boundedWeakForcing_iff_of_elementaryEmbedding`, `boundedWeakForcing_or_not`, `boundedWeakForcing_iff_of_tupleElementaryEquivalent`, `exists_countable_boundedGeneric_errStruct`, `exists_singular_boundedGeneric_errStruct` |
| §4.2.2: Malitz preservation theorem (`theorem:Malitz-preservation`) | `MalitzChain.lean`, `MalitzPreservation.lean` | `malitz_preservation` |
| §4.2.2: Borel-to-$\mathcal{L}_{\omega_1,\omega}$ coding & bi-analyticity of $X_\psi$ | `BorelCoding.lean` | `BuiltFrom`, `borel_decoder`, `thTheory`, `thModelSet`, `measurableSet_thModelSet` |
| §1 & §4: Main theorems (`theorem:interpolation`, Remark 4.2, amalgamation proof of `lemma:n-extensions-forcing`, `theorem:preservation`, `theorem:Malitz-interpolation`, `theorem:Malitz-preservation`, `theorem:Malitz-preservation-consequence`, `theorem:preservationctble`) | `MainTheorems.lean` | `theorem_interpolation`, `theorem_interpolation_exists`, `theorem_interpolation_forall`, `theorem_interpolation_universe`, `weakForcingInf_of_isNElementary_via_amalgamation`, `isBoldfaceSigma0_modelsOf_of_isFinitaryExists`, `theorem_interpolation_from_countable_equiv`, `theorem_preservation`, `theorem_preservation_alt`, `preservation_exists_succ_of_isNElementary`, `theorem_malitz_interpolation`, `theorem_malitz_preservation`, `theorem_malitz_preservation_consequence`, `theorem_preservationctble`, `theorem_preservationctble_alt` |
| §2.2 & §4.1: Full Remark 4.2 `(1) ↔ (2)` equivalence, Lévy-to-alternation & Borel pointclass bridges, and sharpness | `VaughtRemark.lean` | `isInfExists_of_isLevySigma`, `isInfForall_of_isLevyPi`, `isBoldfaceSigma0_iff_isBorelSigma`, `isBoldfacePi0_iff_isBorelPi`, `remark_vaught_finitary_exists_iff`, `remark_vaught_finitary_forall_iff`, `remark_vaught_finitary_qf_iff`, `cardGe_two_modelsOf_eq_univ`, `not_exists_isFinitaryForall_one_equiv_cardGe_two` |
