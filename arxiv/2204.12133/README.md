# Non-deterministic Algebraic Rewriting as Adjunction (`arXiv:2204.12133v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Non-determinsitic algebraic rewriting as adjunction*
- **Author(s)**: Răzvan Diaconescu
- **Copyright**: Copyright © 2022 Răzvan Diaconescu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.12133 (`arXiv:2204.12133v1`); arXiv math.LO (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

This directory contains a complete formalization of the definitions, lemmas, propositions,
theorems, corollaries, and worked specifications in Răzvan Diaconescu, *Non-deterministic
Algebraic Rewriting as Adjunction* (`arXiv:2204.12133v1`, compiled source
`RewAdj.tex`), proved entirely under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or open conjectures.

### Upstream Foundations

The formalization reuses shared carriers and textbook results from `Mathlib` and `PaperLib`:
- `PaperLib.ModelTheory.ManySorted.Algebra.Syntax`: many-sorted signatures `MSASignature`,
  variable-as-constant extensions `addConstants`, open and ground terms `MSTerm` / `GroundTerm`,
  and conditional equations `CondEq` / sentences `MSSentence`.
- `PaperLib.ModelTheory.ManySorted.Algebra.Basic`: many-sorted algebras `MSAlgebra`,
  homomorphisms `MSHom`, isomorphisms `MSIso`, and Tarski satisfaction.
- `PaperLib.ModelTheory.ManySorted.Algebra.Initial`: equational congruence `EqCon`, quotient
  initial algebras `initialAlgebra`, and initiality lifts.
- `PaperLib.ModelTheory.ManySorted.Algebra.Morphism`: signature morphisms `MSASignatureHom`,
  model and homomorphism reducts, and the `MSA` Satisfaction Lemma.
- `PaperLib.Logic.ProofTheory.Rewriting`: abstract reduction relations and Newman's Lemma
  (`IsTerminating.isConfluent_of_isLocallyConfluent`).

### Explicit Hypothesis Notes

- In Section 5 (`NormalFormAlgebra.lean`, `Computation.lean`, `Completeness.lean`), the initial
  normal-form quotient isomorphisms (`termEqNFIsoInitial`, `eqNFIsoInitial`) and the concrete
  computational soundness/completeness theorems (`concreteSoundnessHom`, `concrete_soundness`,
  `concreteCompletenessHom`, `concrete_completeness`, `operationalDenotationalPOAIso`) explicitly
  carry unconditional-equation hypotheses `∀ e ∈ E₀, e.IsUnconditional` and
  `∀ e ∈ E₁, e.IsUnconditional`, matching the unconditional rewrite rules used in Sections 5.1–5.4;
  `NormalFormErrata.lean` demonstrates that all three isomorphisms fail when conditional equations
  are permitted in either `E₀` or `E₁`.
- Minor mathematical inaccuracies discovered in the source preprint (with compiling counterexamples
  and sharp repairs, including Section 5 Example , addition-extended
  `BUBBLE-SORT`, and `0_{E₀}` vs `0_E` Boolean protection) are recorded in [Formalization Notes](#formalization-notes).

## Module Map

Root import: `Papers/arxiv_2204_12133.lean`

- `Papers/arxiv_2204_12133/PreorderedAlgebra.lean` — Section 3.1: `POASignature`, `TransAtom`,
  `POAAtom`, `HornSentence`, `CondTrans`, `POASentence`, `POAlgebra`, `POAHom`, `POAIso`,
  `poaIso_iff_bijective`, `POAlgebra.IsInitialFor`.
- `Papers/arxiv_2204_12133/SignatureMorphism.lean` — Sections 3.1–3.2: Tarski satisfaction
  (`POASentence.Realize`, `HornSentence.HoldsIn`, `CondTrans.HoldsIn`), `POASignatureHom`, model
  and homomorphism reducts, and the `POA` Satisfaction Lemma (`poaSentence_realize_map`,
  `condTrans_holdsIn_map`).
- `Papers/arxiv_2204_12133/Rewriting.lean` — Sections 4.1–4.2: rewriting contexts
  (`GroundContext`, `SysGroundContext`, `AlgContext`, `SysAlgContext`), step operator `stepOp`,
  stages `rewStage`, relations `rewStep` and `rewRel`, stage union theorem
  (`rewRel_iff_exists_rewStage`), `rewPOA`, `rewPOA_models`, `rewLiftHom`, and exact context
  agreement theorems (`rewRel_eq_groundRewRel_of_termGenerated`,
  `rewRel_eq_unrestrictedRewRel_of_noSysToDataOp`).
- `Papers/arxiv_2204_12133/Examples.lean` — Sections 3.1–3.2.1: bijective non-isomorphism example
  (`isEmpty_poaIso_twoConst`), `BUBBLE-SORT` models (`bubbleTotalPOA`, `bubbleSwapPOA`,
  `bubblePermInvPOA`, `not_append_monotone_listInversions`), and inversion semi-invariant /
  termination (`wellFounded_bubbleSwapStep`, `bubbleNonIncrHorn_holdsIn`,
  `bubbleDistinctStrictDecrSent_realize`, `not_bubbleStrictDecrHorn_holdsIn`).
- `Papers/arxiv_2204_12133/FreeExamples.lean` — Sections 3.1 & 4.3: `SOLUTIONS` models
  (`solModelA`, `solModelB`, `solModelC`), free rewriting models (`rewPOA_bubbleSort_eq`,
  `unguardedBubbleSwap_ne_rewRel`, `rewPOA_sol_eq`, `sol_nondeterministic_four`), and user-defined
  `BUBBLE-SORT` (`isEmpty_msIso_initialAlgebra_userBubbleRawEqs`,
  `nonempty_msIso_initialAlgebra_userBubbleEqs`,
  `nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs`).
- `Papers/arxiv_2204_12133/Adjunction.lean` — Section 4.3: `POAModelCat`, `forgetPOA`, `freePOA`,
  strongly persistent free–forgetful adjunction `rewAdjunction` (`freePOA ⋙ forgetPOA = 𝟭 _`),
  initiality of `(0_E, ⇒*_{Γ/E})` (`isInitialFor_initialRewPOA`), and context counterexamples
  (`not_monotone_groundRewRel_loose`, `not_monotone_id_unrestrictedRewRel_mixed`).
- `Papers/arxiv_2204_12133/NormalFormAlgebra.lean` — Sections 5.1–5.2: `NFAlgebra`, `NFHom`,
  oriented equational rewriting (`eqStep`, `eqRewRel`, `IsNormalForm`, `IsConfluent`,
  `IsTerminating`, `normalFormOf`), `eqNFAlgebra`, `eqNFHom`, `termEqNFIsoInitial`, and
  `eqNFIsoInitial`.
- `Papers/arxiv_2204_12133/NormalFormErrata.lean` — Section 5: counterexamples demonstrating that
  allowing conditional equations in `E₀` or `E₁` falsifies `N_E ≅ 0_E`, `N_{E₁ / E₀} ≅ 0_{E₀ ∪ E₁}`,
  and `\eqref{poa-comp}` (`nfErrCondE1_term_isEmpty_msIso`, `nfErrCondE1_emptyE0_isEmpty_poaIso`,
  `nfErrUncondE1_condE0_isEmpty_poaIso`).
- `Papers/arxiv_2204_12133/Computation.lean` — Sections 5.2–5.3: isomorphism transport, `nfStep`,
  `nfRewRel`, `IsCoherent`, bidirectional counterexamples to the informal multi-step gloss of
  Example  (`CohMultiStepGloss`, `cohGloss_not_imp_isCoherent`,
  `isCoherent_not_imp_cohGloss`), operational `POA` (`nfPOA`, `compRewPOA`), and soundness
  (`nfSoundnessHom`, `concreteSoundnessHom`, `concrete_soundness`).
- `Papers/arxiv_2204_12133/Completeness.lean` — Section 5.4: `HasConstPremises`, `IsPremiseSort`,
  `HasNoJunk`, `HasNoConfusion`, `nfPOA_models`, `nfPOA_models_of_noJunk`, abstract and concrete
  completeness (`nfCompletenessHomOfComp`, `nfCompletenessHom`, `concreteCompletenessHom`,
  `concrete_completeness`), `operationalDenotationalPOAIso`, and concrete non-degenerate witness
  `compWitnessPOAIso`.
- `Papers/arxiv_2204_12133/CompBubbleExample.lean` — Section 5: user-defined `BUBBLE-SORT`
  convergence modulo associativity (`compBubbleE0Iso`, `compBubbleE1_isTerminating`,
  `compBubbleE1_isConfluent`), vacuous coherence (`compBubble_isCoherent`), `0_E` Boolean
  protection (`compBubble_hasConstPremises`, `compBubble_hasNoJunk`, `compBubble_hasNoConfusion`),
  and refutations on `0_{E₀}` (`not_compBubble_hasNoJunk_E0`,
  `compBubble_completeness_counterexample`, `compBubble_isEmpty_poaHom_operational`).
- `Papers/arxiv_2204_12133/BubbleAddExample.lean` — Section 5.2: addition-extended `BUBBLE-SORT`
  non-termination refutations on `0_{E₀}` (`bubbleAdd_eqStep_true_self`,
  `bubbleAdd_eqStep_false_self`, `not_bubbleAdd_isTerminating`, `not_bubbleAdd_hasNoJunk_E0`),
  abstract normal-form homomorphism repair (`bubbleAddBeta`, `bubbleAddBeta_ne_id`), and
  non-trivial coherence (`bubbleAdd_rewStep_nonempty`, `bubbleAdd_isCoherent`).
- `Papers/arxiv_2204_12133/BetaFailExample.lean` — Sections 5.2–5.3: `BETA-FAIL` modulo AC
  (`betaFailInitialIso`, `betaFail_isTerminating`, `betaFail_isConfluent`), coherence failure
  (`betaFail_coherence_counterexample`, `betaFail_not_isCoherent`), and failure of monotonicity for
  `nfRewRel` (`betaFail_not_monotone_union`).
- `Papers/arxiv_2204_12133/MSAmalgamation.lean` — Section 6: `IsMSAmalgamationSquare`,
  `IsPOAAmalgamationSquare`, canonical quotient pushouts `msaPushout`, and model amalgamation for
  arbitrary `MSASignature` pushout squares (`msa_isAmalgamationSquare_of_isPushout`).
- `Papers/arxiv_2204_12133/POAAmalgamation.lean` — Section 6: canonical quotient pushouts
  `poaPushout`, `surj_union_sysSorts_of_isPushout`, and model amalgamation for arbitrary
  `POASignature` pushout squares (`poa_isAmalgamationSquare_of_isPushout`).
- `Papers/arxiv_2204_12133/Amalgamation.lean` — Section 6: `MSA` and `POA` theories, theory
  pushouts (`msTheory_isPushout_of_sigPushout`, `poaTheory_isPushout_of_sigPushout`), theory
  amalgamation (`msTheory_amalgamation_of_isPushout`, `poaTheory_amalgamation_of_isPushout`), and
  compositionality of algebraic rewriting (`rewPOA_reduct_eq_iff`, `rewriting_amalgamation`,
  `rewriting_amalgamation_sortwise`, `rewriting_amalgamation_set_union`).

## Formalization Notes

This note documents nine mathematical inaccuracies in the compiled preprint
`RewAdj.tex` (`arXiv:2204.12133v1`, *Non-deterministic Algebraic
Rewriting as Adjunction* by Răzvan Diaconescu) observed during formalization. Each entry includes a
compiling Lean counterexample on genuine mathematical carriers under the paper's standing
assumptions, together with the repaired formulation proved in `Papers/arxiv_2204_12133/`.

### 1. Off-Hole Context Arguments on Arbitrary (Loose) Algebras

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 4.1, Definition (Rewriting
  contexts, lines 1305–1349) compared with the proof of Proposition 4.2 (,
  lines 1445–1510, specifically line 1495).
- **Statement in source**: The context definition specifies off-hole arguments as $(S, F)$-terms
  (i.e., closed ground terms over the signature), whereas Proposition 4.2 claims that
  $(B, \Rightarrow^*_{\Gamma/B})$ is a preordered algebra for every $(D \cup S, F)$-algebra $B$ and
  its proof plugs arbitrary elements $b_i \in B$ into off-hole argument positions.
- **Why it fails**: If $B$ is not generated by closed ground terms, an element $b \in B$ unreachable
  from closed ground terms cannot appear as an off-hole argument in a ground-term context
  (`groundRewRel`). Hence, if $x \Rightarrow^* y$ and $b$ is unreachable, monotonicity of an
  operation $f(x, b) \Rightarrow^* f(y, b)$ fails for `groundRewRel`.
- **Counterexample (`Papers/arxiv_2204_12133/Adjunction.lean`)**:
  `not_monotone_groundRewRel_loose` constructs a 4-element loose algebra `looseGroundAlg` over a
  single-sort signature with constants `0`, `1` and binary `f` such that `0 → 1`, element `2` is
  unreachable by ground terms, `f(0, 2) = 2`, and `f(1, 2) = 3`; then `groundRewRel` satisfies
  `0 ≤ 1` and `2 ≤ 2` but not `2 ≤ 3`, whereas `rewRel` relates `2` and `3`.
- **Repair (`Papers/arxiv_2204_12133/Rewriting.lean`, `Adjunction.lean`)**: Off-hole context
  arguments range over carrier elements of $B$ (`SysAlgContext` / `rewRel`). When $B$ is
  ground-term-generated (including all initial algebras `0_E`),
  `rewRel_eq_groundRewRel_of_termGenerated` and `initialRewRel_eq_groundRewRel` prove that `rewRel`
  coincides identically with `groundRewRel`.

### 2. Intermediate Data-Sort Spine Nodes in Mixed $(D, S, F)$ Signatures

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 4.1, Definition of
  $\Gamma(\Omega)$ (lines 1358–1373, specifically line 1364) compared with Theorem 4.4
  (`rew-adjoint`, lines 1560–1644, specifically lines 1610–1614).
- **Statement in source**: The definition of $\Gamma(\Omega)$ requires the output sort of the
  context $c[z]$ to be a system sort and the hole sort to match the transition sort, without
  explicitly ruling out intermediate data sorts along the path from $z$ to the root of $c[z]$.
- **Why it fails**: In a preordered $(D, S, F)$-algebra $A$, operations with a data-sort output do
  not preserve preorders (data sorts carry equality rather than a preorder), and a
  $(D \cup S, F)$-homomorphism $h : B \to A$ is not forced to satisfy $h(x) \le h(y)$ when $x$ and
  $y$ are related only by a transition routed through an intermediate data sort.
- **Counterexample (`Papers/arxiv_2204_12133/Adjunction.lean`)**:
  `not_monotone_id_unrestrictedRewRel_mixed` exhibits a mixed signature `mixedSpineSig` with data
  sort `Unit`, system sorts `Bool`, constants `a, b : → false`, `p : false → ()`, and
  `q : () → true`, together with a term-generated model `mixedSpinePOA` satisfying `a → b` where
  `q(p(a)) = false` and `q(p(b)) = true` are incomparable under the discrete preorder on `true`.
  Allowing `p` along the context spine (`unrestrictedRewRel`) relates `false` to `true` at sort
  `true`, breaking Theorem 4.4 even for `MSHom.id`.
- **Repair (`Papers/arxiv_2204_12133/Rewriting.lean`)**: Every intermediate node along the context
  spine from hole to root must have a system sort (`SysAlgContext`), matching line 1610–1614 of
  the proof of Theorem 4.4. Whenever no operation maps a system sort to a data sort (in particular
  when $D = \emptyset$), `rewRel_eq_unrestrictedRewRel_of_noSysToDataOp` proves exact equality
  with `unrestrictedRewRel`.

### 3. `BUBBLE-SORT` Swap Guard and Inversion-Preorder Monotonicity

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 3.1, Example
   items 2 and 3 (lines 1064–1078), and Section 4.3, Example
   (lines 1653–1660).
- **Statements in source**:
  - Item 2 defines the second preorder on $\omega^*$ as the reflexive-transitive closure of
    $(l\, m\, n\, l') \to (l\, n\, m\, l')$ for all $l, l' \in \omega^*$ and $m, n \in \omega$
    (without $n < m$), and Example  identifies this second model with the
    free rewriting model `rewPOA {bubbleSortRule} bubbleSortMS`.
  - Item 3 defines a preordered model on $\omega^*$ by $l \le l' \iff \mathrm{inv}(l) \le
    \mathrm{inv}(l')$.
- **Why they fail**:
  - Without the condition $n < m$, item 2 makes `[1, 2] ≤ [2, 1]`, which does not hold in
    `rewPOA {bubbleSortRule} bubbleSortMS`.
  - For item 3, raw inversion comparison is not preserved by list concatenation (`append`), so it
    does not form a `POAlgebra`: `[2, 2]` and `[0, 3]` both have $0$ inversions and `[1]` has $0$,
    yet `[2, 2] ++ [1] = [2, 2, 1]` has $2$ inversions while `[0, 3] ++ [1] = [0, 3, 1]` has $1$.
- **Counterexamples (`Papers/arxiv_2204_12133/Examples.lean`, `FreeExamples.lean`)**:
  `unguardedBubbleSwap_ne_rewRel` witnesses `Relation.ReflTransGen UnguardedBubbleSwapStep [1, 2] [2, 1]`
  while `not_rewRel_bubbleSort_sorted` proves `¬ rewRel {bubbleSortRule} bubbleSortMS () [1, 2] [2, 1]`;
  `not_append_monotone_listInversions` witnesses the concatenation failure for raw inversion count.
- **Repairs (`Papers/arxiv_2204_12133/Examples.lean`, `FreeExamples.lean`)**: Adding the guard
  $n < m$ (`BubbleSwapStep` / `bubbleSwapPOA`) yields `rewPOA_bubbleSort_eq`. Intersecting
  inversion monotonicity with permutation equivalence (`l.Perm l' ∧ listInversions l ≤ listInversions l'`)
  yields a genuine preordered algebra (`bubblePermInvPOA`) in which `bubbleSortRule` still fails
  (`not_bubbleSortRule_holdsIn_bubblePermInvPOA`).

### 4. Strict Inversion-Decrease Horn Clause in Section 3.2.1

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 3.2.1 (lines 1253–1261).
- **Statement in source**: The text displays the Horn sentence
  $\forall \{s, s'\}\, (s \to s') \implies (i(s) > i(s') = \mathrm{true})$ as a transition-conditioned
  termination/semi-invariant property of `BUBBLE-SORT`.
- **Why it fails**: In every `POA` model, the relation interpreting $\to$ is a preorder and hence
  reflexive. Setting $s' = s$ (for instance $s = s' =$ `[]`) makes $s \to s'$ true while
  $i(s) > i(s)$ is false.
- **Counterexample (`Papers/arxiv_2204_12133/Examples.lean`)**:
  `not_bubbleStrictDecrHorn_holdsIn` proves `¬ bubbleStrictDecrHorn.HoldsIn bubbleSwapInvPOA`.
- **Repairs (`Papers/arxiv_2204_12133/Examples.lean`)**: `bubbleNonIncrHorn_holdsIn` proves the
  non-increasing Horn sentence $\forall \{s, s'\}\, (s \to s') \implies (i(s) < i(s') =
  \mathrm{false})$, `bubbleDistinctStrictDecrSent_realize` proves the first-order `POA` sentence
  $\forall \{s, s'\}\, ((s \to s') \wedge \neg(s = s')) \to (i(s') < i(s) = \mathrm{true})$, and
  `bubbleSwapStep_inversions` / `wellFounded_bubbleSwapStep` prove strict inversion decrease and
  termination on single `BubbleSwapStep` transitions.

### 5. Missing Identity Laws for `nil` in User-Defined `BUBBLE-SORT`

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 4.3, Example
   (lines 1730–1759, referencing the list signature in lines
  1020–1025).
- **Statement in source**: The example takes $E$ to consist only of the three defining equations of
  `<` together with list concatenation associativity, and asserts that $0_E$ is the many-sorted
  algebra of lists of natural numbers.
- **Why it fails**: Without the monoid unit equations `nil ++ l = l` and `l ++ nil = l`, `0_E` is
  the free semigroup with an unrelated element `nil`, so the congruence classes of `nil` and
  `nil ++ nil` remain distinct and `0_E` is not isomorphic to `List ℕ`.
- **Counterexample (`Papers/arxiv_2204_12133/FreeExamples.lean`)**:
  `isEmpty_msIso_initialAlgebra_userBubbleRawEqs` proves
  `IsEmpty (MSIso (initialAlgebra userBubbleRawEqs) userBubbleMS)`.
- **Repair (`Papers/arxiv_2204_12133/FreeExamples.lean`)**: Adjoining the unit axioms
  `nil ++ l = l` and `l ++ nil = l` (`userBubbleEqs`) yields
  `nonempty_msIso_initialAlgebra_userBubbleEqs` (`initialAlgebra userBubbleEqs ≅ userBubbleMS`)
  and `nonempty_poaIso_rewPOA_initialAlgebra_userBubbleEqs`.

### 6. Omitted Unconditionality Restriction on Equations in Section 5

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 2 (lines 546–548, which
  define `"equations"` to mean conditional equations unless explicitly qualified as
  `"unconditional equations"`) compared with Section 5 (lines 1839–1844, 1916–1919, `\eqref{poa-comp}`
  at lines 1939–1943, Examples at lines 2001–2025, and Corollary  at lines
  2391–2426).
- **Statement in source**: Section 5 states that for a partition $E = E_0 \cup E_1$ of a set $E$
  of equations such that $\Rightarrow^*_{E_1/E_0}$ is confluent and terminating on $0_{E_0}$ (and
  similarly for $N_E \cong 0_E$ on $0_{(S,F)}$), the normal-form algebra $N_{E_1/E_0}$ is
  isomorphic to the initial algebra $0_E$ (lines 1916–1919, 2005–2009), and under coherence,
  constant-valued premises, no-junk, and no-confusion (lines 2391–2426),
  $(0_E, \Rightarrow^*_{\Gamma/E}) \cong (N_{E_1/E_0}, \Rightarrow^*_{\Gamma/\llbracket\_\rrbracket})$
  (`\eqref{poa-comp}`), without explicitly stating that $E_0$ and $E_1$ consist of
  unconditional equations.
- **Why it fails**: In equational rewriting by $E_1$ on $B = 0_{(S,F)}$ or $B = 0_{E_0}$, the
  premise of a conditional equation in $E_1$ is checked for equality in $B$ (modulo $E_0$),
  whereas in $0_{E_0 \cup E_1}$ conditional premises can fire using equations from $E_0 \cup E_1$
  and unconditional equations in $E_1$ cannot retroactively trigger conditional rules in $E_0$.
  Hence $N_{E_1/E_0}$ can fail conditional equations from $E_0$ or $E_1$ that hold in $0_{E_0 \cup E_1}$.
- **Counterexamples (`Papers/arxiv_2204_12133/NormalFormErrata.lean`)**: Over the four-constant
  single-sort signature `nfErrSig` ($a, b, c, d$) with `nfErrEqAB` ($a = b$) and `nfErrCondEq`
  ($(a = b) \Rightarrow (c = d)$):
  1. For conditional `E₁ = {nfErrEqAB, nfErrCondEq}` on `termAlgebra` (and with `E₀ = ∅`, `Γ = ∅`),
     rewriting only reduces $a \to b$ (since $a \neq b$ in $0_\emptyset$), so $N_{E_1}$ has three
     elements $\{b, c, d\}$ and falsifies `nfErrCondEq` (`nfErrCondE1_term_not_models`,
     `nfErrCondE1_emptyE0_not_models`), while all convergence and completeness hypotheses hold
     (`nfErrCondE1_emptyE0_isTerminating`, `nfErrCondE1_emptyE0_isConfluent`,
     `nfErrCondE1_emptyE0_isCoherent`, `nfErrCondE1_emptyE0_completeness_hyps`), yielding
     `nfErrCondE1_term_isEmpty_msHom`, `nfErrCondE1_term_isEmpty_msIso`,
     `nfErrCondE1_emptyE0_isEmpty_msIso`, and `nfErrCondE1_emptyE0_isEmpty_poaIso`.
  2. Even when `E₁ = {nfErrEqAB}` is unconditional, for conditional
     `E₀ = {nfErrCondEq}` and `Γ = ∅`, `[a] ≠ [b]` in `0_{E₀}`, so $N_{E_1/E_0}$ again has three
     elements $\{[b], [c], [d]\}$ and falsifies `nfErrCondEq` (`nfErrUncondE1_condE0_not_models`),
     yielding `nfErrUncondE1_condE0_isEmpty_msHom`, `nfErrUncondE1_condE0_isEmpty_msIso`, and
     `nfErrUncondE1_condE0_isEmpty_poaIso`.
- **Repair (`Papers/arxiv_2204_12133/NormalFormAlgebra.lean`, `Computation.lean`, `Completeness.lean`)**:
  `termEqNFIsoInitial`, `eqNFAlgebra_models_union`, `eqNFIsoInitial`, `concreteSoundnessHom`,
  `concrete_soundness`, `concreteCompletenessHom`, `concrete_completeness`, and
  `operationalDenotationalPOAIso` explicitly require `e.IsUnconditional` for all equations in
  $E_0$ and $E_1$, matching all Maude/CafeOBJ rewrite examples in Section 5.

### 7. Multi-Step Coherence Gloss in Example 

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 5.2, Example
   (lines 2053–2058) compared with Definition (lines 2037–2051).
- **Statement in source**: Example  states that for $B = 0_{E_0}$,
  $N = N_{E_1/E_0}$, and $\beta = \llbracket\_\rrbracket$, $\Gamma$ being
  $\llbracket\_\rrbracket$-coherent *"means that"* whenever $t_{E_0} \to_{\Gamma/E_0} t'_{E_0}$
  there exists $u$ such that $\llbracket t_{E_0}\rrbracket \Rightarrow^*_{\Gamma/E_0} u_{E_0}$ and
  $\llbracket u_{E_0}\rrbracket = \llbracket t'_{E_0}\rrbracket$ (`CohMultiStepGloss`).
- **Why it fails**: Because intermediate $\Gamma$-steps along a multi-step operational chain
  $\Rightarrow^*_{\Gamma/\llbracket\_\rrbracket}$ normalize by $E_1$ after *every* $\Gamma$-step
  (`nfStep`), omitting intermediate $E_1$-normalizations makes `CohMultiStepGloss` fail in **both**
  directions:
  1. For $\{a, b, c\}$, $E_0 = \emptyset$, $E_1 = \{a = b\}$, $\Gamma = \{b \to a, a \to c\}$,
     `CohMultiStepGloss` holds ($b \to a$ in $0$ steps, $a \to c$ via $b \to a \to c$ in $2$ steps),
     yet `nfStep` from $b$ only loops at $b$, so `¬ IsCoherent Γ ⟦_⟧`.
  2. For $\{a, b, c_0, c, d\}$, $E_0 = \emptyset$, $E_1 = \{a = b, c_0 = c\}$,
     $\Gamma = \{c_0 \to d, c \to a, b \to d\}$, `IsCoherent Γ ⟦_⟧` holds ($c \to a$,
     $\llbracket a\rrbracket = b \to d$), yet `c_0 → d` cannot be simulated by $\Rightarrow^*_{\Gamma/\emptyset}$
     from $\llbracket c_0\rrbracket = c$ without re-normalizing $a$ to $b$.
- **Counterexamples & repair (`Papers/arxiv_2204_12133/Computation.lean`)**:
  `cohGloss_not_imp_isCoherent` and `isCoherent_not_imp_cohGloss` refute both directions of
  `CohMultiStepGloss`, while `isCoherent_eqNFHom_iff` (Definition at lines 2037–2051) and
  `isCoherent_of_exists_rewStep` (valid $0$- or $1$-step diagram criterion) supply the repair.

### 8. Non-Termination Modulo $E_0$ in Addition-Extended `BUBBLE-SORT`

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 5.2, Example
  , Part 2 (lines 2084–2112).
- **Statement in source**: The example moves the three `NAT` equations
  $0 < s(n) = \mathrm{true}$, $n < 0 = \mathrm{false}$, $s(m) < s(n) = (m < n)$ (along with list
  associativity) into $E_0$, puts the two addition equations $m + 0 = m$, $m + s(n) = s(m + n)$
  into $E_1$, and applies Example  with $N = N_{E_1/E_0}$ and
  $\beta = \llbracket\_\rrbracket$.
- **Why it fails**: Because $0 < s(n) = \mathrm{true}$ and $n < 0 = \mathrm{false}$ in $E_0$ are
  variable-erasing equations, reducing $0 + 0$ in $E_1$ inside $0 < s(0 + 0)$ or $(0 + 0) < 0$ yields
  self-loops $\mathrm{true} =_{E_0} (0 < s(0 + 0)) \to_{E_1} (0 < s(0)) =_{E_0} \mathrm{true}$ and
  $\mathrm{false} =_{E_0} ((0 + 0) < 0) \to_{E_1} (0 < 0) =_{E_0} \mathrm{false}$ in
  `eqStep bubbleAddE1 (initialAlgebra bubbleAddE0)`. Hence `eqStep` is not terminating, neither
  `true` nor `false` is a normal form, and $N_{E_1/E_0}$ (`eqNFAlgebra`/`eqNFHom`) fails to exist.
- **Counterexamples & repair (`Papers/arxiv_2204_12133/BubbleAddExample.lean`)**:
  `bubbleAdd_eqStep_true_self`, `bubbleAdd_eqStep_false_self`,
  `not_bubbleAdd_isNormalForm_true`, `not_bubbleAdd_isNormalForm_false`, and
  `not_bubbleAdd_isTerminating` formally refute `eqStep`-termination and normal-form existence at
  sort `Bool`; `bubbleAddNF`, `bubbleAddBeta` (via evaluation homomorphism `baEvalHom`),
  `bubbleAdd_subset_isNormalForm_nat_list` (for `Nat` and `List`), and `bubbleAdd_isCoherent`
  provide the intended abstract `NFHom` formalization.

### 9. $0_{E_0}$ vs $0_E$ Boolean Protection and Completeness Failure for `BUBBLE-SORT`

- **Compiled location (`arXiv:2204.12133v1`)**: `RewAdj.tex`, Section 5.4, Corollary
   (lines 2391–2426), Discussion (lines 2446–2448), and Example (lines
  2458–2465), referencing Examples  (lines 1865–1887) and
   (lines 2063–2112).
- **Statement in source**: Corollary  requires `no junk` and `no confusion`
  for `0_{E_0}`, whereas line 2447 refers to `0_E` and the Example at lines 2458–2465 asserts that
  in *all* `BUBBLE-SORT` variants discussed in the paper the Boolean sort satisfies `no junk` and
  `no confusion`.
- **Why it fails on $0_{E_0}$**:
  1. In Variant 1 (`compBubbleE0 = {assoc}`, `compBubbleE1 = {< axioms}`), `0 < 0` in `0_{E_0}` is
     distinct from `true` and `false` (`not_compBubble_hasNoJunk_E0`), and concrete completeness
     (`\eqref{poa-comp}`) **itself fails** because `[1, 0] ⇒* [0, 1]` holds in `0_E` while `rewStep`
     is empty on `0_{E_0}` (`compBubble_completeness_counterexample`,
     `compBubble_isEmpty_poaHom_operational`).
  2. In Variant 2 (`bubbleAddE0`, `bubbleAddE1`), `(0 + 0) < (0 + 0)` cannot be reduced modulo
     `bubbleAddE0`, so `HasNoJunk` also fails on `0_{E_0}` (`not_bubbleAdd_hasNoJunk_E0`).
- **Counterexamples & repair (`Papers/arxiv_2204_12133/CompBubbleExample.lean`, `BubbleAddExample.lean`)**:
  `not_compBubble_hasNoJunk_E0`, `compBubble_completeness_counterexample`,
  `compBubble_isEmpty_poaHom_operational`, and `not_bubbleAdd_hasNoJunk_E0` establish the
  refutations on $0_{E_0}$; `compBubble_hasConstPremises`, `compBubble_hasNoJunk`, and
  `compBubble_hasNoConfusion` formalize Boolean protection on the full initial algebra
  $0_E = 0_{E_0 \cup E_1}$ (i.e., $E'_0 = E, E'_1 = \emptyset$, `NFAlgebra.id`) matching line 2447.
