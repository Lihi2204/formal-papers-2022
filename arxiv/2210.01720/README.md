# Formalization of `arXiv:2210.01720`: A Categorical Proof of the Carathéodory Extension Theorem

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A categorical proof of the Carathéodory extension theorem*
- **Author(s)**: Ruben Van Belle
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2210.01720 (`arXiv:2210.01720v3`); arXiv math.CT (2022)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a complete Lean 4 formalization of Ruben Van Belle's preprint
*"A categorical proof of the Carathéodory extension theorem"* (`arXiv:2210.01720v3`, submitted
2022-10-04, `main.tex`). All definitions, intermediate lemmas,
propositions, theorems, corollaries, examples, remarks, and appendices are formalized under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2210_01720`, built on canonical Mathlib carriers (`Bicategory.Strict`,
`StrictPseudofunctor`, `Cat`, `Functor.Final`, `WidePullbackShape`, `MeasureTheory.IsSetAlgebra`,
`MeasurableSpace.generateFrom`, `MeasureTheory.Measure`, and `ℝ≥0∞`).

Four verified mathematical errata in the source preprint (along with a design note on the
`Cat`-valued generalization of Section 4) are documented in
[Formalization Notes](#formalization-notes), accompanied by compiling counterexamples in
`ErrataCounterexamples.lean` and sharp repaired statements in the main modules.

## Module Map

| Module | Paper Sections & Content |
| --- | --- |
| `Papers/arxiv_2210_01720.lean` | Umbrella module re-exporting all 14 submodules |
| `Defs.lean` | Shared definitions: `StrictPosetFunctor`, `StrictTrans`, `SigmaTrans`, `LaxSigmaTrans`, `ColaxSigmaTrans`, `StrictPosetTrans`, `IsLeftExtension`, `IsRightExtension`, `pointwiseLan`/`Ran`, `IsKappaDirected` |
| `Transformations.lean` | Section 2 (Definitions 2.1–2.3; Propositions 2.4, 2.6; Corollaries 2.5, 2.7) and auxiliary weakly final functor lemmas (`WeaklyFinal`, `weaklyFinal_iff_iSup_eq`) |
| `Extensions.lean` | Section 3 (Lemmas 3.1–3.2; Propositions 3.3–3.4, 3.6–3.7, 3.9; Remark 3.5; Corollary 3.8) and Section 5 (Theorems 5.1–5.2) |
| `LaxCoends.lean` | Appendix A (lax/colax cowedges and coends) and Section 4, Proposition 4.2 construction of `F^#` |
| `LaxLiftCoend.lean` | Section 4, Proposition 4.2 proof that `F^# A` is the lax coend of `C(-, A) × F(-)` |
| `ColaxCoends.lean` | Section 4 (dual construction following Proposition 4.3) of `F_#` and proof that `F_# A` is the colax coend |
| `MonadFormula.lean` | Section 4, Propositions 4.1 and 4.4 (with dual), counit `l'`, Theorem 4.5 (colaxification formula), and Remark 4.6 |
| `FreeStrictification.lean` | Section 4, Proposition 4.3 and subsequent prose (`F^#`, `F_#`, `F^#_#` free strictification adjunctions and comparison diamond) |
| `Premeasures.lean` | Section 6.1 (Propositions 6.1, 6.4; Theorem 6.2; repaired Lemma 6.3 on `CountablePreMble`) and shared premeasure carriers |
| `PartPremeasures.lean` | Section 6.2 (Propositions 6.6, 6.10; Theorem 6.7; repaired Lemma 6.9 on `CountablePartPreMble`) |
| `OuterPremeasures.lean` | Section 6.1 Proposition 6.5 and Section 6.2 Propositions 6.11–6.13 and Corollary 6.14 |
| `FiniteOuterPremeasures.lean` | Appendix B (Theorem B.1; Corollaries B.2–B.3) |
| `Caratheodory.lean` | Section 7 (Lemma 7.1; Propositions 7.2, 7.5; Theorems 7.3–7.4 bridged to `MeasureTheory.Measure`; Example 7.6; Remark 7.7) |
| `ErrataCounterexamples.lean` | Compiling counterexamples for the four verified source discrepancies (plus the `Cat`-valued unquotiented-triple obstruction in Section 4) |

## Main Results Correspondence

| Paper Result | Lean Declaration(s) | Module |
| --- | --- | --- |
| Prop 2.4, Cor 2.5 | `isLUB_laxSup`, `gc_forget_rightAdjointLax`, `gc_leftAdjointColax_forget` | `Transformations.lean` |
| Prop 2.6, Cor 2.7 | `strictness_tfae`, `isLUB_strictifyLax_iSup`, `isGLB_strictifyColax_iInf` | `Transformations.lean` |
| Lem 3.1, Lem 3.2 | `IsObjectwiseLeftExtension.isProperLeftExtension_*`, `isLeftExtension_of_gc` | `Extensions.lean` |
| Props 3.3–3.4, Rem 3.5 | `gc_sigmaRestrict_sigmaRan`, `gc_laxRestrict_laxRan`, `forget_laxRan_le_sigmaRan_forget` | `Extensions.lean` |
| Prop 3.6, Prop 3.7, Cor 3.8, Prop 3.9 | `gc_laxLanOfRightAdjointComm_restrict`, `gc_strictRestrict_strictRan`, `strict_isProperLeftExtension_iff_isProperRightExtension` | `Extensions.lean` |
| Prop 4.1 | `laxBar_eq_laxBar_empty`, `satisfiesStrictness_of_empty` | `MonadFormula.lean` |
| Prop 4.2 (+ dual $F_\#$) | `laxLift_isLaxCoend`, `colaxLift_isColaxCoend` | `LaxLiftCoend.lean`, `ColaxCoends.lean` |
| Prop 4.3 (+ dual $F_\#$, $F_\#^\#$) | `laxLiftStrictEquiv`, `colaxLiftStrictEquiv`, `sumLiftStrictEquiv` (+ poset `OrderIso`s) | `FreeStrictification.lean` |
| Prop 4.4, Thm 4.5, Rem 4.6 | `colax_eq_laxBar_of_monadSupFormula`, `monadFormula_app_obj`, `monadFormula_satisfiesStrictness` | `MonadFormula.lean` |
| Thm 5.1, Thm 5.2 | `isObjectwiseLeftExtension_pointwiseLanSigma`, `isObjectwiseLeftExtension_pointwiseLanColax` | `Extensions.lean` |
| Prop 6.1, Thm 6.2, Lem 6.3, Prop 6.4 | `Premeasure.toTotalStrictTrans`, `premeasureOrderIsoTotal`, `CountablePreMble.hasPullbacks`, `totalG_preservesDirectedSup` | `Premeasures.lean` |
| Prop 6.5 | `total_satisfiesStrictness`, `total_strictifyLax_premeasure_apply` | `OuterPremeasures.lean` |
| Prop 6.6, Thm 6.7, Lem 6.9, Prop 6.10 | `OuterPremeasure.toPartLaxTrans`, `outerPremeasureOrderIso`, `CountablePartPreMble.hasPullbacks`, `partG_preservesDirectedSup` | `PartPremeasures.lean` |
| Props 6.11–6.13, Cor 6.14 | `part_satisfiesStrictness`, `strictifyLax_toPartLaxTrans`, `premeasure_iSup_isLUB`, `part_rightAdjointLax_apply`, `strictifyColax_toPartColaxTrans` | `OuterPremeasures.lean` |
| Lem 7.1, Prop 7.2 | `partSigmaTransOrderIsoOne`, `caratheodory_sigmaRan_one`, `caratheodory_laxRan_app_obj`, `caratheodory_isProperRightExtension_laxRan` | `Caratheodory.lean` |
| Thm 7.3, Thm 7.4 (Carathéodory) | `caratheodory_strictRan_isProper`, `caratheodory_premeasure_extension`, `sigmaPremeasureOrderIsoMeasure`, `caratheodory_extension_theorem` | `Caratheodory.lean` |
| Prop 7.5, Ex 7.6, Rem 7.7 | `caratheodory_colaxLan_exists_objectwise_proper`, `example76_no_left_extension`, `finite_premeasure_unique_extension` | `Caratheodory.lean` |
| App. A, App. B (Thm B.1, Cors B.2–B.3) | `IsLaxCoend`, `IsColaxCoend`; `outerPremeasure_isFinite_iff_restrict`, `outerPremeasure_bar_univ_eq`, `outerPremeasure_bar_restrict_eq` | `LaxCoends.lean`, `FiniteOuterPremeasures.lean` |

## Formalization Notes

Source: Ruben Van Belle, *"A categorical proof of the Carathéodory extension theorem"*,
`arXiv:2210.01720v3` (`main.tex`, single submitted version, 2022-10-04).

Items 1–4 below document verified mathematical errata in `main.tex` whose statements or proof steps
require adjustment under the paper's standing assumptions; each is backed by a compiling
counterexample in `Papers/arxiv_2210_01720/ErrataCounterexamples.lean` and a proved repair in the
main modules. The final note documents a design detail specific to our `Cat`-valued generalization
of Section 4.

---

### 1. Absence of Pullbacks in $\mathbf{Set}_c^f$ and $\mathbf{Part}_c^f$ (Section 6, Lemmas 6.3 and 6.9)

- **Compiled location**: `main.tex`, Section 6.1, Lemma 6.3 (lines 755–762), and Section 6.2,
  Lemma 6.9 (lines 836–841).
- **Issue**: Lemma 6.3 asserts that $\mathbf{Set}_c^f$ (countable sets with maps whose preimages of
  finite/cofinite sets are finite/cofinite) has pullbacks and that the functor
  $i : \mathbf{Set}_c^f \to \mathbf{PreMble}$ sending $A$ to $(A, \mathcal{F}_A)$ preserves them.
  In the proof (line 759), the fiber product $P = \{(a, b) \mid s(a) = t(b)\}$ has projection
  $p_1^{-1}(\{a\}) = \{a\} \times t^{-1}(\{s(a)\})$, which can be infinite and coinfinite when
  $t^{-1}(\{s(a)\})$ is infinite — so $p_1$ is not a morphism of $\mathbf{Set}_c^f$, and no
  pullback exists in $\mathbf{Set}_c^f$ at all. The same failure occurs in $\mathbf{Part}_c^f$
  for Lemma 6.9.
- **Counterexample**: Taking $s = t : \mathbb{N} \to \mathbf{2}$ sending $0 \mapsto 0$ and
  $n + 1 \mapsto 1$ in `CountableFinSet`, `erratum2_countableFinSet_no_pullback` proves
  `¬ HasPullback natToFin2FinMap natToFin2FinMap`. Taking $s = t : \mathbb{N} \rightharpoonup \mathbf{1}$
  (total constant map) in `CountablePartFinSet`, `erratum2_countablePartFinSet_no_pullback` proves
  `¬ HasPullback natToUnitPartFinMap natToUnitPartFinMap` (`ErrataCounterexamples.lean`).
- **Repair**: Enlarge the indexing categories from finite/cofinite countable sets to countable
  premeasurable spaces `CountablePreMble` ($\mathbf{PreMble}_c$, whose objects are countable sets
  equipped with an arbitrary set algebra containing all singletons) and `CountablePartPreMble`
  ($\mathbf{PartPreMble}_c$). Both categories contain $\mathbf{Set}_c^f$ and $\mathbf{Part}_c^f$
  respectively, have all finite wide pullbacks preserved by the forgetful functors to
  $\mathbf{PreMble}$ and $\mathbf{PartPreMble}$ (`Premeasures.lean`, `PartPremeasures.lean`), and
  support the exact same representation theorems and Carathéodory extension proof.

---

### 2. Failure of Empty-Meet Preservation on $\Sigma$ and Proof of Proposition 4.1 (Section 4 & Section 6.2)

- **Compiled location**: `main.tex`, Section 2 (line 163), Section 4 (line 417 and proof of
  Proposition 4.1, lines 424–444), and Section 6.2 (lines 787–789 and 849–876).
- **Issue**: Sections 2–4 assume as a standing hypothesis that $Gf$ preserves *all* meets (including
  the empty meet $\top$) for every $f \in \Sigma$, and the proof of Proposition 4.1 uses this to
  obtain left adjoints $F^\Sigma$ and $F_c^\Sigma$ to the inclusions
  $[F, G]^\Sigma \to [F, G]^\emptyset$ and $[F, G]_c^\Sigma \to [F, G]_c^\emptyset$. However, in
  Section 6.2, $\Sigma$ consists of all injective partial maps (including non-surjective ones such
  as $\emptyset \rightharpoonup \mathbf{1}$). For any non-surjective $f \in \Sigma$ and
  $b \notin \mathrm{im}(f)$, $(Gf)(\top)_b = \sum_{f(a) = b} \infty = 0 \neq \infty = \top_b$, so
  $Gf$ does not preserve empty meets. Moreover, the inclusions
  $[F_\mathcal{B}, G]^\Sigma \to [F_\mathcal{B}, G]^\emptyset$ and
  $[F_\mathcal{B}, G]_c^\Sigma \to [F_\mathcal{B}, G]_c^\emptyset$ do not preserve $\top$ and
  therefore admit no left adjoints.
- **Counterexample**: `erratum3_partG_not_preservesInfOn_inj` proves
  `¬ PreservesInfOn partG injPartMorphism`, and `erratum3_sigmaIncl_no_leftAdjoint` proves that
  neither `sigmaInclEmpty X` nor `colaxSigmaInclEmpty X` has a left adjoint
  (`ErrataCounterexamples.lean`).
- **Repair**: Replace full meet preservation `PreservesInfOn G S` in Sections 2–4 by the strictly
  weaker pair of hypotheses `PreservesNonemptyInfOn G S` (nonempty meets) and `HasColaxTop F G S`
  (existence of a greatest colax $S$-transformation dominating all $S$-transformations), which are
  automatically implied by `PreservesInfOn G S` and satisfied by `(partF X, partG, injPartMorphism)`.
  Proposition 4.1 is then proved directly without left adjoints to the forgetful inclusions
  (`Transformations.lean`, `MonadFormula.lean`, `OuterPremeasures.lean`).

---

### 3. Nonexistence of Left Adjoints to $F_\mathcal{B} f$ for $f \in \Sigma$ (Section 7.2, Proof of Proposition 7.5)

- **Compiled location**: `main.tex`, Section 7.2, proof of Proposition 7.5 (line 977).
- **Issue**: To invoke Theorem 5.2, the proof of Proposition 7.5
  asserts that for every injective finite partial map $f : A \to B$, the map
  $(F_\mathcal{B} f)_* : F_\mathcal{B} B \to F_\mathcal{B} A$ sending $(B_b)_{b \in B}$ to
  $(B_{f(a)})_{a \in A}$ is left adjoint to $F_\mathcal{B} f$. In fact, $(F_\mathcal{B} f)_*$ is
  a *right* adjoint when $f$ is surjective, and when $f$ is non-surjective (such as
  $\emptyset \rightharpoonup \mathbf{1}$) and $X$ is nonempty, $F_\mathcal{B} f$ sends the unique
  element of $F_\mathcal{B} \emptyset$ to the empty partial indicator on $\mathbf{1}$, which is
  not $\top$ in $F_\mathcal{B} \mathbf{1}$ (as $X \in \mathcal{B}$ is nonempty). Thus
  $F_\mathcal{B} f$ does not preserve $\top$ and has no left adjoint at all.
- **Counterexample**: `erratum4_partF_no_leftAdjoint_of_inj` (`ErrataCounterexamples.lean`) proves
  that for any nonempty premeasurable space `X`, `(partF X).map emptyToOnePart` admits no left
  adjoint.
- **Repair**: The *statement* of Proposition 7.5 holds unconditionally. In `Caratheodory.lean`
  (`caratheodory_colaxLan_exists_objectwise_proper`), it is proved directly by verifying that the
  pointwise left Kan extension along $\iota_A$ is already a colax $\Sigma$-transformation (using
  directed-join preservation of `partG.map f`, directedness of $\iota_A \downarrow x$, and direct
  fiber evaluation for injective partial maps $f \in \Sigma$), followed by properness from full
  faithfulness of $\iota_A$.

---

### 4. Nonexistence of the Left Carathéodory Extension for a Finite Premeasure (Section 7.2, Remark 7.7)

- **Compiled location**: `main.tex`, Section 7.2, Remark 7.7 (lines 986–988, final sentence).
- **Issue**: Remark 7.7 correctly notes (by the $\pi$-$\lambda$ theorem) that a finite premeasure
  $\rho$ on $(X, \mathcal{B})$ has a unique measure extension $\mu$ on $(X, \sigma(\mathcal{B}))$,
  and then concludes: *"In particular, the left and right Carathéodory extension exist and are
  equal."* That final sentence is false in general: a left Carathéodory extension $\mu_{\mathrm{L}}$
  must satisfy $\mu_{\mathrm{L}} \leq \nu$ for *every* measure $\nu$ with
  $\nu|_{\mathcal{B}} \geq \rho$, including measures that strictly exceed $\rho$ on $\mathcal{B}$
  (such as $\infty$ on $\mathcal{B}$).
- **Counterexample**: On $\mathbb{Q}$ with the interval algebra $\mathcal{B}_{\mathbb{Q}}$
  generated by $\{(a, b] \cap \mathbb{Q} \mid a, b \in \mathbb{Q}\}$ (whose generated
  $\sigma$-algebra is $\mathcal{P}(\mathbb{Q})$), let $\rho$ be the strictly positive finite
  premeasure assigning weight $2^{-e(q) - 1}$ to each $q \in \mathbb{Q}$ under an injection
  $e : \mathbb{Q} \hookrightarrow \mathbb{N}$ (`Encodable.encode`, `ratFinPremeasure`). For any $q_0 \in \mathbb{Q}$, the
  measure $\nu$ setting $\nu(\{q_0\}) = 0$ and $\nu(\{q\}) = \infty$ for $q \neq q_0$ satisfies
  $\nu(B) = \infty \geq \rho(B)$ for every nonempty $B \in \mathcal{B}_{\mathbb{Q}}$ (since every
  nonempty $B \in \mathcal{B}_{\mathbb{Q}}$ contains a point distinct from $q_0$). Any left
  extension $\mu$ of $\rho$ would therefore satisfy $\mu(\{q_0\}) \leq \nu(\{q_0\}) = 0$ for every
  $q_0 \in \mathbb{Q}$, forcing $\mu = 0$ and contradicting $\mu(\mathbb{Q}) \geq \rho(\mathbb{Q}) > 0$.
  This is proved as `erratum5_finite_premeasure_no_leftExtension` (`ErrataCounterexamples.lean`).
- **Repair**: The uniqueness part of Remark 7.7 holds and is formalized in `Caratheodory.lean`
  (`finite_premeasure_unique_extension` and `finite_premeasure_unique_premeasure_extension`),
  showing that for any finite premeasure $\rho$, there is a unique measure on
  $(X, \sigma(\mathcal{B}))$ extending $\rho$, which coincides with the right Carathéodory
  extension.

---

### Generalization Note: Quotiented Morphism Triples in the `Cat`-Valued Lax/Colax Coends (Section 4)

In `main.tex`, Section 4 works over a poset-enriched category $\mathcal{C}$ and $\mathbf{Pos}$-valued
functors $F : \mathcal{C} \to \mathbf{Pos}$, so Proposition 4.2 (defining $F^\# A$ as the poset
induced by the preorder $\mathcal{P}_A$) and the dual prose discussion of $F_\# A$ following
Proposition 4.3 are valid as stated: every hom-category is a poset and the induced posets are thin.

In our formalization (`LaxCoends.lean`, `LaxLiftCoend.lean`, `ColaxCoends.lean`,
`FreeStrictification.lean`), we generalize Section 4 from poset-enriched categories to arbitrary
strict 2-categories (`Bicategory.Strict`) and `Cat`-valued 2-functors. In that more general
`Cat`-valued setting, bare morphism triples $(s : B_2 \to B_1, \alpha : g_1 s \Rightarrow g_2,
u : y_1 \to Fs(y_2))$ do not satisfy the 2-cell coherence axiom for a (co)lax cowedge whenever
$\mathcal{C}$ has a non-identity 2-cell (as witnessed on `BoolTwoCat` by
`erratum1_unquotiented_laxLift_not_laxCoend` and `erratum1_unquotiented_colaxLift_not_colaxCoend`
in `ErrataCounterexamples.lean`). Quotienting the pre-morphism triples by the 2-cell congruence
`LaxLiftRel` (resp. `ColaxLiftRel`) resolves this obstruction and yields the general `Cat`-valued
lax and colax coend constructions `LaxLiftObj`/`LaxLiftHom` and `ColaxLiftObj`/`ColaxLiftHom`,
which specialize back to Proposition 4.2 and Proposition 4.3 in the poset-enriched setting.
