# Sets Completely Separated by Functions in Bishop Set Theory

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Author**: Iosif Petrakis
- **Title**: *Sets completely separated by functions in Bishop Set Theory*
- **Source**: `arXiv:2208.07826v1` (*Notre Dame Journal of Formal Logic*, 2024, DOI
  `10.1215/00294527-2024-0010`; compiled LaTeX source `main.tex`, ending at `\end{document}` on
  line 3489)
- **Umbrella module**: [`Papers/arxiv_2208_07826.lean`](Papers/arxiv_2208_07826/)

## Source & Attribution

- **Title**: *Sets completely separated by functions in Bishop Set Theory*
- **Author(s)**: Iosif Petrakis
- **Copyright**: Copyright © 2022 Iosif Petrakis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2208.07826 (`arXiv:2208.07826v1`); arXiv math.LO (2022), DOI `10.1215/00294527-2024-0010`
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all formalizable definitions, remarks, lemmas, propositions, corollaries,
theorems, and inclusions in Sections 2–8 of `arXiv:2208.07826v1` inside
`namespace Papers.arxiv_2208_07826` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero `sorry`s, no custom axioms, and no external unproved pillars. It reuses
the canonical `Topology.BishopSet`, `Topology.BishopFun`, and `Topology.BishopSubset` carriers from
`PaperLib.Topology.BishopSpace.Setoid`. Note that the Lean formalization works in classical
Lean logic rather than a constructive metalanguage, and three statements in the source whose
unqualified forms are refuted by counterexamples are paired with compiling disproofs (including
inhabited function-set witnesses) and repaired theorems in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Paper section & labels | Lean module | Main formalized results |
| :--- | :--- | :--- |
| Sec. 2 | [`SetsWithInequality.lean`](Papers/arxiv_2208_07826/SetsWithInequality.lean) | `IneqSet`, `IneqSet.ofBishopSubset`, apartness/tightness/discreteness axioms, `\mathbf{SetIneq}`, canonical structures on `Topology.BishopSet`, Cauchy/finite non-examples |
| Sec. 2 | [`FamiliesWithInequality.lean`](Papers/arxiv_2208_07826/FamiliesWithInequality.lean) | `DepOp` (via `BishopSet.depOpSet`), `IneqFamily`, Sigma- and Pi-sets, `sigma_isApartness`, `sigma_isDiscrete` (repaired), `sigma_isTight`, `not_isDiscrete_sigma_of_nonDiscrete_index`, `exists_not_isDiscrete_sigma_of_fiber_isDiscrete` |
| Sec. 3 | [`FunctionInducedInequality.lean`](Papers/arxiv_2208_07826/FunctionInducedInequality.lean) | `ExtFunSet`, `RealFunSet`, `inducedEq`, `inducedNe`, `IsSeparating`, `HasInducedIneq`, all 7 parts of , monotonicity, `idSingleton`, `distSet`, `constSet` |
| Sec. 4, Sec. 8 inclusion | [`CompletelySeparated.lean`](Papers/arxiv_2208_07826/CompletelySeparated.lean) | `ComplSepSet`, `AffineFun`, `\mathbf{SetComplSep}`, `\mathbf{SetAffine}`, full/faithful inclusions `\mathbf{SetAffine} \subset \mathbf{SetComplSep} \subseteq \mathbf{SetIneq}`, products (`IsLimit`), function sets, subsets (`ofBishopSubset`) |
| Sec. 4 | [`FamiliesCompletelySeparated.lean`](Papers/arxiv_2208_07826/FamiliesCompletelySeparated.lean) | `ComplSepFamily`, `sepIneqFamily`, `sepComplSepFamily`, `ComplSepFamily.pi`, `piProjAffine`, `sigmaHatUnion` criteria, `natFinComplSepFamily` witness |
| Sec. 4 | [`GlobalFamilies.lean`](Papers/arxiv_2208_07826/GlobalFamilies.lean) | `GlobalIneqFamily`, `GlobalComplSepFamily`, `GlobalComplSepFamily.sigma`, `IsStronglyExtensionalPi`, `sigmaPullback`, `pr₂Pi_isStronglyExtensional`, `realShiftGlobalFamily` |
| Sec. 5 | [`FreeComplSep.lean`](Papers/arxiv_2208_07826/FreeComplSep.lean) | `free`, universal property (`freeInclusion`, `freeLift`), quotient surjection `freeQuotientMap_isSurjective`, `freeForgetAdjunction` (`Free ⊣ Frg`) |
| Sec. 6 | [`StoneCech.lean`](Papers/arxiv_2208_07826/StoneCech.lean) | `FunctionSpace` (`prodIsLimit`), `stoneCechObj`, `tauStarRhoSetIso`, `rhoLift`, `rhoEmbAdjunction`, `stoneCechProdIso`, `stoneCechComplSepIso`, empty and inhabited counterexamples refuting global `Emb ⊣ ρ`, repaired `embSepRhoSepAdjunction` |
| Sec. 7 | [`EmbeddingLemma.lean`](Papers/arxiv_2208_07826/EmbeddingLemma.lean) | `IneqFamily.homFamily`, `evalMap`, `evalMap_isEmbedding_of_isSeparating`, `evalMap_isStronglyExtensional`, `realSeqEvalMap` |
| Sec. 7 | [`TychonoffEmbedding.lean`](Papers/arxiv_2208_07826/TychonoffEmbedding.lean) | `FunctionSpace.dual`, `dualFunctor`, `SepFunctionSpace.doubleDualIso` + empty/inhabited counterexamples, `powReal`, `tychonoffEmbedding_of_isTight`, `isTight_inducedBy_of_affine_embedding`, metric space witnesses |

## Formalization Notes

Reference source: Iosif Petrakis, *Sets completely separated by functions in Bishop Set Theory*
(`arXiv:2208.07826v1`, compiled LaTeX source `main.tex`). All three items below occur inside
compiled text prior to `\end{document}` (line 3489).

---

### 1. Proposition 2.7, part 2 (, `main.tex:1459-1461`)

### Statement discrepancy
The second claim of Proposition 2.7 states:
> *If $\overline{\lambda}_0(i)$ is discrete for every $i \in I$, then $\sum_I \Lambda$ is discrete.*

The hypothesis that the index set $\mathbf{I}$ itself is discrete is omitted from the proposition
statement, even though the proof (`main.tex:1497`) explicitly invokes `"As I is discrete"`.

### Counterexamples (`FamiliesWithInequality.lean`)
- `Papers.arxiv_2208_07826.IneqFamily.not_isDiscrete_sigma_of_nonDiscrete_index`: takes the
  non-discrete apartness set `boolEmptyIneqSet` (`Bool` with propositional equality `=` and empty
  inequality relation) as the index set $\mathbf{I}$ and the constant family
  `IneqFamily.const boolEmptyIneqSet IneqSet.bool2`, whose every fiber `IneqSet.bool2` is
  discrete, and proves `¬ (IneqFamily.const boolEmptyIneqSet IneqSet.bool2).sigma.IsDiscrete`.
- `Papers.arxiv_2208_07826.IneqFamily.exists_not_isDiscrete_sigma_of_fiber_isDiscrete`: packages
  this witness as `∃ (I : IneqSet.{0}) (Λ : IneqFamily.{0, 0} I), (∀ i, (Λ.fiber i).IsDiscrete) ∧
  ¬ Λ.sigma.IsDiscrete`.

### Repaired formalization (`FamiliesWithInequality.lean`)
- `Papers.arxiv_2208_07826.IneqFamily.sigma_isDiscrete` adds the explicit hypothesis
  `hI : I.IsDiscrete`.

---

### 2. Proposition 6.3, part 2 (, `main.tex:2822, 2829-2882`)

### Statement discrepancy
The second adjunction claim of Proposition 6.3 asserts globally that $\mathrm{Emb} \dashv \rho$
between $\mathbf{SetAffine}$ and $\mathbf{FunSpace}$. When a function space $(Y, =_Y; G)$ is
not separating ($y =_{(Y, G)} y'$ does not imply $y =_Y y'$), both the adjunction bijection and the
proof's backward step (`main.tex:2835-2836`) fail — even when $G$ is inhabited (such as
$G = \mathrm{Const}(\mathrm{Bool})$ from `main.tex:1719`):
1. For $X = (\mathbf{R}; \{\mathrm{id}_{\mathbb{R}}\})$ and $Y = (\mathrm{Bool}, =; \emptyset)$
   (or $X = (\mathrm{Bool}, \top, \bot; \mathrm{Const})$ and the inhabited function space
   $Y = (\mathrm{Bool}, =; \mathrm{Const}(\mathrm{Bool}))$),
   $\mathrm{Hom}_{\mathbf{FunSpace}}(\mathrm{Emb}(X), Y)$ contains distinct constant arrows
   `true` and `false`, whereas $\rho(Y)$ carries the indiscrete equality $=_{(Y, G)} = \top$,
   making $\mathrm{Hom}_{\mathbf{SetAffine}}(X, \rho(Y))$ a subsingleton.
2. In `main.tex:2835-2836`, an affine map
   $h \colon (\mathbf{X}; F) \to (\rho Y, =_G, \neq_G; \rho G)$ only preserves $=_X$ into $=_G$,
   not into $=_Y$.

### Counterexamples (`StoneCech.lean`)
- `Papers.arxiv_2208_07826.not_nonempty_embRhoAdjunction`: proves
  `¬ Nonempty (embFunctor.{0} ⊣ rhoFunctor.{0})` via `X = AffineSet.mk ComplSepSet.real` and
  `Y = boolEmptyFunSpace`.
- `Papers.arxiv_2208_07826.not_equiv_hom_emb_rho_boolConst`: refutes the adjunction hom-set
  equivalence on the inhabited function space `boolConstFunSpace = (Bool, =; Const(Bool))`
  (`boolConstFunSpace_funSet_nonempty`).
- `Papers.arxiv_2208_07826.not_isBishopFun_boolTriv_to_bool` and
  `Papers.arxiv_2208_07826.not_isBishopFun_boolTriv_to_boolConst`: show that
  $\mathrm{id}_{\mathrm{Bool}}$ is an affine arrow from `boolTrivComplSepSet` into
  `stoneCechObj boolEmptyFunSpace` (and `stoneCechObj boolConstFunSpace`) yet not an
  equality-preserving function into `(\mathrm{Bool}, =)`.

### Repaired formalization (`StoneCech.lean`)
- `Papers.arxiv_2208_07826.SepFunctionSpace` restricts $\mathbf{FunSpace}$ to the full
  subcategory of separating function spaces (`toFunctionSpace.funSet.IsSeparating`), where both
  `Papers.arxiv_2208_07826.embSepRhoSepAdjunction` (`embSepFunctor ⊣ rhoSepFunctor`) and
  `Papers.arxiv_2208_07826.rhoSepEmbSepAdjunction` (`rhoSepFunctor ⊣ embSepFunctor`) hold;
  `Papers.arxiv_2208_07826.stoneCechProdIso` proves binary product preservation
  $\rho_{F \otimes G}(\mathbf{X} \times \mathbf{Y}) \cong
  \rho_F(\mathbf{X}) \times \rho_G(\mathbf{Y})$ unconditionally across $\mathbf{FunSpace}$.

---

### 3. Section 7 double-dual identification (`main.tex:3080-3083`)

### Statement discrepancy
Immediately following Definition , the prose claims for a general function space
$(X, =_X; F)$ that $(X, =_X; F)$ is isomorphic in $\mathbf{FunSpace}$ to
$(\widehat{X}, =_{\widehat{X}}; \widehat{F})$ via $x \mapsto \widehat{x}$ and
$\widehat{x} \mapsto x$. When $F$ does not separate points of $X$, pointwise equality
$=_{\widehat{X}}$ on $F$ collapses non-equivalent points of $X$, preventing $\widehat{x} \mapsto x$
from being equality-preserving or an inverse morphism.

### Counterexamples (`TychonoffEmbedding.lean`)
- `Papers.arxiv_2208_07826.not_nonempty_iso_doubleDual_boolEmpty`: proves
  `IsEmpty (boolEmptyFunSpace ≅ boolEmptyFunSpace.doubleDual)`, since
  `boolEmptyFunSpace.doubleDual` is a `Subsingleton` while `true ≠ false` in
  `boolEmptyFunSpace`.
- `Papers.arxiv_2208_07826.not_nonempty_iso_doubleDual_boolConst`: proves
  `IsEmpty (boolConstFunSpace ≅ boolConstFunSpace.doubleDual)` on the inhabited function space
  `boolConstFunSpace = (Bool, =; Const(Bool))`.

### Repaired formalization (`TychonoffEmbedding.lean`)
- `Papers.arxiv_2208_07826.SepFunctionSpace.doubleDualIso` establishes the double-dual
  isomorphism for all separating function spaces `SepFunctionSpace`.
