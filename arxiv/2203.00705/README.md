# The Complete Picard Vessiot Closure (`arXiv:2203.00705v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Andy R. Magid, *The Complete Picard Vessiot Closure* (`arXiv:2203.00705v1`),
covering every compiled definition, construction, lemma, proposition, theorem, corollary, and the
Section 4 iterated logarithmic counterexample in `main.tex`
(compiled lines 1--668 up to `\end{document}`; uncompiled draft lines following `\end{document}`
are excluded).

## Formalization Notes

Notes on source discrepancies encountered while formalizing Andy R. Magid, *The Complete Picard
Vessiot Closure* (`arXiv:2203.00705v1`, `main.tex`, compiled lines
1--668 up to `\end{document}`). Every item below is proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with explicit counterexamples, non-vacuity realizations, and
repaired downstream theorems.

---

### 1. Sign in the Second-Order Differential Equation for $z_a$ (Section 4)

- **Source location**: `main.tex:295` (Section 4,
  `arXiv:2203.00705v1`).
- **Source statement**: For $F = C(t)$ with $t' = 1$, $y' = t^{-1}$, and $z_a' = ((y+a)t)^{-1}$
  ($a \in C$), the compiled preprint displays the second-order equation
  $$(y+a)t Y'' - (y+a+1) Y' = 0$$
  for $z_a$.
- **Note**: Because $((y+a)t)' = y' t + (y+a) = 1 + y + a$, differentiating
  $z_a' = ((y+a)t)^{-1}$ gives
  $$z_a'' = -\frac{y + a + 1}{((y+a)t)^2} = -\frac{y + a + 1}{(y+a)t} z_a',$$
  so the linear term carries a `+` sign rather than a `-` sign. Over any characteristic-zero
  differential extension of $(C(t), d/dt)$, substituting $z_a$ into the displayed left-hand side
  yields $-2(y+a+1)((y+a)t)^{-1} \ne 0$.
- **Lean witness & non-vacuity**:
  - `Papers.arxiv_2203_00705.diffEq_iteratedLog_source_sign_ne_zero` proves that for any
    characteristic-zero field $C$ and differential extension $\Omega$ of `(RatFunc C, ratFuncDeriv C)`,
    $((y+a)t) z_a'' - (y+a+1) z_a' \ne 0$ whenever $y' = t^{-1}$ and $z_a' = ((y+a)t)^{-1}$.
  - Non-vacuity and explicit instantiation inside the complete Picard--Vessiot closure
    `CompletePVClosure (ratFuncDeriv C)` (and specifically over `AlgebraicClosure ℚ` and `ℂ`) are
    established in `Papers.arxiv_2203_00705.exists_iteratedLogSystem_in_completePVClosure`,
    `Papers.arxiv_2203_00705.completePVClosure_ratFunc_algClosureRat_example`, and
    `Papers.arxiv_2203_00705.completePVClosure_ratFunc_complex_example`.
- **Repair & downstream formalization**:
  - `Papers.arxiv_2203_00705.diffEq_iteratedLog_repaired` proves the corrected identity
    $((y+a)t) z_a'' + (y+a+1) z_a' = 0$.
  - The remaining Section 4 auxiliary equations (`diffEq_ratFunc_X`, `diffEq_y_add_C_add_one`,
    `diffEq_leading_coeff_iteratedLog`), algebraic independence, LIPV/non-LPV behavior, and
    wreath-product Galois groups are formalized unconditionally.

---

### 2. Subgroup Closure Condition in Theorem 5 (Section 5)

- **Source location**: `main.tex:623-636` (Section 5, Theorem 5, `arXiv:2203.00705v1`).
- **Source statement**: Theorem 5 states that for a normal locally iterated Picard--Vessiot (LIPV)
  extension $K$ of $F$, the Galois correspondence $E \mapsto G(K/E)$ and $H \mapsto K^H$ sets up an
  order-reversing bijection between differential intermediate fields of $K/F$ and "closed
  subgroups of $G(K/F)$". No topology or closure operator on $G(K/F)$ is specified in the compiled
  text; Section 3 (`main.tex:259-262`) shows only that $M \mapsto G(K/M)$ is injective with right
  inverse $H \mapsto K^H$ on the image.
- **Discrepancy under standard group/proaffine topologies**: In Section 4, for
  the iterated logarithmic extension $E = F(y, \{z_a \mid a \in C\})$ over $F = C(t)$, the
  differential Galois group satisfies $G(E/F)^{\mathrm{op}} \simeq \mathrm{Map}(C, C) \rtimes C$.
  Here $E$ is a normal LIPV extension of $F$ inside $F_\infty$, yet the proper subgroup
  `shiftDiffGalSubgroup` (corresponding to `shiftSubgroup C = {(0, b) | b ∈ C}`) is closed in the
  Krull topology, closed in the IPV-stabilizer topology, and Zariski-closed in the proaffine
  coordinate ring $C[\{X_c \mid c \in C\}, Y]$, while its fixed field collapses to `⊥` ($F$). Thus
  $G(E/E^H) = \top \ne H$, so none of these standard topological/Zariski closures characterize
  Galois-closed subgroups for general normal LIPV extensions. (Over `ℂ`, right translation by
  `Complex.exp` also fails to preserve the polynomial coordinate ring $C[\{X_c \mid c \in C\}, Y]$.)
- **Lean witness & non-vacuity**:
  - `Papers.arxiv_2203_00705.shiftDiffGalSubgroup_counterexample_to_topological_fundamental`
    combines `shiftDiffGalSubgroup_ne_top`, `isClosed_shiftDiffGalSubgroup_krull`,
    `isClosed_shiftDiffGalSubgroup_ipv`, `isWreathZariskiClosed_shiftSubgroup`, and
    `diffFixedField_shiftSubgroup_eq_bot`.
  - Instantiation as a normal LIPV subfield of `CompletePVClosure (ratFuncDeriv C)` (and explicit
    specializations over `ℂ` and `AlgebraicClosure ℚ`, together with right-translation
    non-polynomiality `evalWreathCoord_right_trans_exp` and `complex_exp_not_mem_range_evalWreathCoord`)
    are proved in `Papers.arxiv_2203_00705.exists_normalLIPV_counterexample_to_topological_fundamental`,
    `Papers.arxiv_2203_00705.completePVClosure_ratFunc_complex_example`, and
    `Papers.arxiv_2203_00705.completePVClosure_ratFunc_algClosureRat_example`.
- **Repair & downstream formalization**:
  - `Papers.arxiv_2203_00705.IsGaloisClosedSubgroup` formalizes the Galois-closure condition
    $G(K/K^H) = H$. Every Galois-closed subgroup is Krull-closed
    (`Papers.arxiv_2203_00705.isClosed_krull_of_isGaloisClosedSubgroup`) and IPV-stabilizer closed
    (`Papers.arxiv_2203_00705.isClosed_ipv_of_isGaloisClosedSubgroup`), strictly strengthening both
    topological conditions.
  - Using `IsGaloisClosedSubgroup`, the formalization proves the fixed-field theorem for arbitrary
    normal LIPV extensions (`Papers.arxiv_2203_00705.diffFixedField_fixingSubgroup_of_isNormalLIPV`)
    and the full bijection and order-reversing isomorphism of Theorem 5
    (`Papers.arxiv_2203_00705.fundamental_normalLIPV_galoisClosed_equiv`,
    `Papers.arxiv_2203_00705.fundamental_normalLIPV_galoisClosed`,
    `Papers.arxiv_2203_00705.diffGalIntermediateFixingSubgroup_le_iff_le_of_isNormalLIPV`,
    `Papers.arxiv_2203_00705.diffFixedField_le_iff_le_of_isGaloisClosedSubgroup`).

## Source & Attribution

- **Title**: *The Complete Picard Vessiot Closure*
- **Author(s)**: Andy R. Magid
- **Copyright**: Copyright © 2022 Andy R. Magid (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.00705 (`arXiv:2203.00705v1`, submitted 2022-03-01); arXiv math.AC (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Context

- **Axioms**: Every declaration across all 14 leaf modules and `Papers/arxiv-2203.00705.lean` uses
  only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero
  published-pillar axioms, and zero conjecture assumptions.
- **Namespace**: All declarations are scoped inside `namespace Papers.arxiv_2203_00705` and reuse
  canonical differential-algebra carriers from `PaperLib` (`IntermediateField.IsDifferentialIntermediateField`,
  `Derivation.diffGal`, `Derivation.IsDifferentialAlgHom`, `Derivation.IsPicardVessiotExtension`,
  `Derivation.HasNoNewConstants`, `RatFunc.deriv`) and `Mathlib`.
- **Source Clarifications / Repairs**: Two Case-1 clarifications and repairs are proved with explicit
  counterexamples, non-vacuity realizations in `CompletePVClosure`, and full amended theorems in
  [Formalization Notes](#formalization-notes):
  1. The displayed minus sign in Section 4 (`main.tex:295`) for $z_a''$ is refuted by
     `diffEq_iteratedLog_source_sign_ne_zero` and repaired in `diffEq_iteratedLog_repaired`.
  2. In Theorem 5 (`main.tex:623-636`), Section 4's `shiftDiffGalSubgroup`
     refutes naive Krull, IPV-stabilizer, and proaffine Zariski closure as the subgroup-closure
     condition (`shiftDiffGalSubgroup_counterexample_to_topological_fundamental`,
     `exists_normalLIPV_counterexample_to_topological_fundamental`), while Galois closure
     `IsGaloisClosedSubgroup` ($G(K/K^H) = H$) strengthens those topologies and yields the full
     fixed-field and Galois bijection theorems (`diffFixedField_fixingSubgroup_of_isNormalLIPV`,
     `fundamental_normalLIPV_galoisClosed`).

## Module Map

- [`Papers/arxiv-2203.00705.lean`](Papers/arxiv_2203_00705/): root umbrella exporting all 14 leaf
  modules.
- [`PicardVessiotFoundations.lean`](Papers/arxiv_2203_00705/PicardVessiotFoundations.lean): differential extensions,
  generated differential subfields $F\langle S\rangle$, fixed fields $E^H$, monic scalar linear
  differential operators, scalar/matrix PV equivalence, PV existence/uniqueness/normality, and
  $E^{G(E/F)} = F$.
- [`IteratedPicardVessiot.lean`](Papers/arxiv_2203_00705/IteratedPicardVessiot.lean): `IsPVSubfieldStep`, IPV towers and
  extensions (Definition 2), LIPV extensions (Definition 3), compositum closure
  (Lemma 2), and normal LIPV extensions (Definition 4).
- [`PVClosureStep.lean`](Papers/arxiv_2203_00705/PVClosureStep.lean): construction of the single-step Picard--Vessiot
  closure `PVClosure D_F` ($F_1$), constant preservation, full solution sets, and finite-subset
  PV exhaustion.
- [`CompleteClosure.lean`](Papers/arxiv_2203_00705/CompleteClosure.lean): intrinsic characterization `IsPVClosure`,
  universal Zorn extension property, and uniqueness of single-step PV closures.
- [`CompleteClosureTower.lean`](Papers/arxiv_2203_00705/CompleteClosureTower.lean): inductive tower `PVTower D_F i` ($F_i$)
  and direct limit `CompletePVClosure D_F` ($F_\infty$), constant preservation, full solution sets
  over $F_\infty$, and LIPV structure.
- [`CompleteClosureUniversal.lean`](Papers/arxiv_2203_00705/CompleteClosureUniversal.lean): intrinsic characterization
  `IsCompletePVClosure`, universal extension and uniqueness (Theorem 1),
  relativization $E_\infty = F_\infty$ (Corollary 1), and embedded
  local PV realization (Lemma 1).
- [`CompleteClosureGalois.lean`](Papers/arxiv_2203_00705/CompleteClosureGalois.lean): setwise invariance of $F_i$,
  surjective restriction maps $G(F_\infty/F) \twoheadrightarrow G(F_i/F)$ and $G(F_j/F)
  \twoheadrightarrow G(F_i/F)$, kernel identification $\ker(G(F_{i+1}/F) \to G(F_i/F)) \simeq
  G(F_{i+1}/F_i)$, and $G(F_\infty/F) \simeq \varprojlim_i G(F_i/F)$.
- [`IteratedLogIndependence.lean`](Papers/arxiv_2203_00705/IteratedLogIndependence.lean): canonical derivation `ratFuncDeriv`
  ($t' = 1$) on `RatFunc C` and full algebraic independence of $(y, \{z_a \mid a \in C\})$ in
  no-new-constants extensions.
- [`IteratedLogSubfields.lean`](Papers/arxiv_2203_00705/IteratedLogSubfields.lean): differential equations for $y$ and $z_a$,
  Section 4 sign discrepancy witness (`diffEq_iteratedLog_source_sign_ne_zero`) and repair
  (`diffEq_iteratedLog_repaired`), and PV/IPV/LIPV subfields $F(y)$, $E_a = F(y, z_a)$, $E$.
- [`WreathCoordinateAlgebra.lean`](Papers/arxiv_2203_00705/WreathCoordinateAlgebra.lean): wreath-product Galois group
  $G(E/F)^{\mathrm{op}} \simeq \mathrm{Map}(C, C) \rtimes C$, non-LPV theorem for $E/F$, shift
  subgroup fixed-field collapse $E^H = F$, proaffine coordinate ring $C[\{X_c \mid c \in C\}, Y]$,
  and non-polynomiality of right translation by `Complex.exp`.
- [`IteratedLogProperties.lean`](Papers/arxiv_2203_00705/IteratedLogProperties.lean): auxiliary coefficient equations,
  stepwise LIPV structure and $G(E/F(y)) \simeq \mathrm{Map}(C, C)$, Krull and IPV-stabilizer
  topologies on `Derivation.diffGal`, Zariski-closed sets `IsWreathZariskiClosed`, and the
  unrestricted topological counterexample `shiftDiffGalSubgroup_counterexample_to_topological_fundamental`.
- [`SemiGalois.lean`](Papers/arxiv_2203_00705/SemiGalois.lean): Section 3 normal intermediate fields (Definition 1),
  automorphism lifting, $F_\infty^{G(F_\infty/E)} = E$, surjective restriction $G(F_\infty/E)
  \twoheadrightarrow G(K/E)$, $K^{G(K/M)} = M$, and semi-Galois correspondence.
- [`IntermediateCharacterization.lean`](Papers/arxiv_2203_00705/IntermediateCharacterization.lean): Section 5 characterizations
  (Theorems 2 and 3), LIPV Zorn extension lemma,
  Proposition 1, normality equivalence (Theorem 4),
  and Theorem 5 via `IsGaloisClosedSubgroup`.
- [`IteratedLogExample.lean`](Papers/arxiv_2203_00705/IteratedLogExample.lean): realization of $y \in F_1$ and
  $\{z_a\} \subseteq F_2$ in `CompletePVClosure (ratFuncDeriv C)`, normality/minimality of $E$,
  non-PVness of $E$, non-normality of $E_a$, counterexample instantiation over `ℂ` and
  `AlgebraicClosure ℚ`, and base-case embedding $C(t) \subseteq C_1 \subseteq C_\infty$.

## Source-to-Lean Correspondence (`main.tex` Lines 1--668)

| Source item (`arXiv:2203.00705v1`) | Lean declarations (`Papers.arxiv_2203_00705.*`) | Module |
| --- | --- | --- |
| Sec. 1 (L45--126): PV foundations & $F_1$ | `IsDiffExtension`, `diffAdjoin`, `diffFixedField`, `IsPicardVessiotExt`, `exists_isPicardVessiotExtFor`, `exists_diffAlgEquiv_of_isPicardVessiotExtFor`, `pv_diffFixedField_top_eq_bot`, `PVClosure`, `isPVClosure_pvClosure` | `PicardVessiotFoundations`, `PVClosureStep`, `CompleteClosure` |
| Sec. 1 (L96--101): $G(F_\infty/F) \simeq \varprojlim G(F_i/F)$ | `map_pvTowerSubfield_eq_self`, `pvTowerInftyDiffGalRestrict_surjective`, `pvTowerDiffGalRestrict_surjective`, `kerPvTowerDiffGalRestrictSuccEquiv`, `diffGalCompletePVClosureEquivLimit` | `CompleteClosureGalois` |
| Sec. 1 (L113--114): $C \subseteq C(t) \subseteq C_1$ | `isAlgClosed_constantSubfield_zeroDeriv`, `exists_ratFunc_embed_pvTowerSubfield_one_of_zeroDeriv` | `IteratedLogExample` |
| Sec. 2, Theorem 1 (L147--206) | `IsCompletePVClosure`, `isCompletePVClosure_completePVClosure`, `exists_ringHom_of_completePVClosure`, `completePVClosure_diffAlgEquiv_of_isCompletePVClosure`, `exists_diffAlgEquiv_of_isCompletePVClosure` | `CompleteClosureUniversal` |
| Sec. 2, Corollary 1 (L215--219) | `isCompletePVClosure_of_intermediateField`, `diffAlgEquiv_completePVClosure_of_intermediateField`, `pvTowerSubfield_over_intermediateField` | `CompleteClosureUniversal` |
| Sec. 2, Lemma 1 (L224--233) | `exists_isPVSubfieldStep_of_completePVClosure`, `exists_isPVSubfieldStep_of_isCompletePVClosure` | `CompleteClosureUniversal` |
| Sec. 3, Definition 1 (L237--242) & semi-Galois (L244--273) | `IsNormalIntermediateField`, `exists_diffGal_extends_of_intermediateField`, `diffFixedField_fixingSubgroup_completePVClosure_eq`, `restrictDiffGalCompletePVClosure_surjective`, `diffFixedField_fixingSubgroup_of_isNormalIntermediateField`, `fixingSubgroup_injective_of_isNormalIntermediateField` | `SemiGalois` |
| Sec. 4 (L274--385): iterated log example | `algebraicIndependent_log_iterated`, `diffEq_log`, `diffEq_iteratedLog_source_sign_ne_zero`, `diffEq_iteratedLog_repaired`, `diffGalIteratedLogEquiv`, `not_exists_isPicardVessiotSubfield_mem_iteratedLog`, `diffGalIteratedLogOverFyEquiv`, `shiftDiffGalSubgroup_counterexample_to_topological_fundamental`, `exists_iteratedLogSystem_in_completePVClosure`, `completePVClosure_ratFunc_complex_example`, `completePVClosure_ratFunc_algClosureRat_example` | `IteratedLogIndependence`, `IteratedLogSubfields`, `WreathCoordinateAlgebra`, `IteratedLogProperties`, `IteratedLogExample` |
| Sec. 5, Definition 2 (L394--400) | `IsIPVDefiningTower`, `IsIPV`, `IsIPVSubfield`, `IsIPV.hasNoNewConstants`, `IsIPV.fg` | `IteratedPicardVessiot` |
| Sec. 5, Theorem 2 (L411--459) | `exists_ipvSubfield_of_diffAdjoin_finset`, `exists_ipvSubfield_of_fg_completePVClosure`, `exists_diffAlgHom_completePVClosure_of_isIPV`, `exists_diffAlgHom_completePVClosure_of_le_isIPV` | `IntermediateCharacterization` |
| Sec. 5, Definition 3 (L464--468) & Lemma 2 (L474--496) | `IsLIPV`, `IsLIPVSubfield`, `isIPVSubfield_sup`, `isLIPVSubfield_sSup`, `isLIPVSubfield_iSup`, `isLIPVSubfield_sup` | `IteratedPicardVessiot` |
| Sec. 5, Theorem 3 (L498--540) | `exists_lipvSubfield_of_completePVClosure`, `exists_diffAlgHom_completePVClosure_extends_of_isLIPV`, `exists_diffAlgHom_completePVClosure_of_isLIPV`, `exists_diffAlgHom_completePVClosure_of_le_isLIPV` | `IntermediateCharacterization` |
| Sec. 5, Definition 4 (L544--548) | `IsNormalLIPV`, `IsPicardVessiotExt.isNormalLIPV` | `IteratedPicardVessiot` |
| Sec. 5, Proposition 1 (L558--578) | `surjective_of_diffAlgHom_completePVClosure`, `diffGalOfDiffAlgHom`, `exists_diffGal_extends_of_isLIPVSubfield_equiv` | `IntermediateCharacterization` |
| Sec. 5, Theorem 4 (L581--614) | `isNormalIntermediateField_iff_isNormalLIPV` | `IntermediateCharacterization` |
| Sec. 5, Theorem 5 (L623--636) | `IsGaloisClosedSubgroup`, `isClosed_krull_of_isGaloisClosedSubgroup`, `isClosed_ipv_of_isGaloisClosedSubgroup`, `normalLIPV_embeds_as_normalIntermediateField`, `diffFixedField_fixingSubgroup_of_isNormalLIPV`, `fundamental_normalLIPV_galoisClosed_equiv`, `fundamental_normalLIPV_galoisClosed` | `IntermediateCharacterization` |

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2203_00705'
lake exe axioms --module 'Papers.arxiv_2203_00705'
```
